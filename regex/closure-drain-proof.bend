import Base
import ./regex.bend as R
import ./closure-budget-proof.bend as Budget
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import ./trie-from-proof.bend as Trie
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Credit: one pop per pending thread, plus two pushes per unseen instruction.
def twice(+n: Nat) -> Nat:
  Nat.add(n, n)

def twice.next(+n: Nat) -> {twice(1n+n) == 2n+twice(n) : Nat}:
  Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, 1n+n), 1n+Nat.add(n, n), N.add_succ(n, n))

def count(xs: List<&2, R.Th>) -> Nat:
  List.length(&2, R.Th, xs)

def credit(+n: Nat, cl: R.Cl) -> Nat:
  R.Cl{stack, seen, _} = cl
  Nat.add(count(stack), twice(Budget.free(n, seen)))

def Live(xs: List<&2, R.Th>, +n: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{R.Th{pc, _}, tail}:
      +Sigma<Target.At(n, pc), _ => Live(tail, n)>

def Pending(st: R.Cl, +n: Nat) -> Data:
  R.Cl{stack, _, _} = st
  Live(stack, n)

def Raised(st: R.Cl, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +n: Nat) -> Data:
  R.Cl{work, now, _} = st
  +Sigma<Live(work, n), _ => +Sigma<N.le(count(work), 2n+count(stack)), _ => {now == seen : R.Trie<Unit>}>>

def same.count(+xs: List<&2, R.Th>) -> N.le(count(xs), 2n+count(xs)):
  N.le_add_left(count(xs), 2n)

def one.count(+xs: List<&2, R.Th>) -> N.le(1n+count(xs), 2n+count(xs)):
  N.le_of_lt(1n+count(xs), 2n+count(xs), N.lt_succ_self(1n+count(xs)))

def assert(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +out: List<&2, R.Th>, +n: Nat, next: Target.At(n, (pc + 1 : U32)), tail: Live(stack, n)) ->
    Raised(R.close.assert(ok, pc, caps, stack, seen, out), stack, seen, n):
  match ok:
    case False{}:
      (tail, (same.count(stack), {==}))
    case True{}:
      ((next, tail), (one.count(stack), {==}))

def expand(+op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>,
    +n: Nat, +fit: N.lt(n, L.pow2(32n)), edges: Target.Lookup(op, U32.to_nat(pc), n), tail: Live(stack, n)) ->
    Raised(R.close.inst(op, pc, caps, stack, seen, out, pos, prev, c), stack, seen, n):
  match op:
    case None{}:
      (tail, (same.count(stack), {==}))
    case Some{R.ISet{_, _}}:
      (tail, (same.count(stack), {==}))
    case Some{R.IMatch{}}:
      (tail, (same.count(stack), {==}))
    case Some{R.IJmp{_}}:
      ((edges, tail), (one.count(stack), {==}))
    case Some{R.ISplit{_, _}}:
      (a, b) = edges
      ((a, (b, tail)), (N.le_refl(2n+count(stack)), {==}))
    case Some{R.ISave{_}}:
      +go = edges
      ((Target.below((pc + 1 : U32), 1n+U32.to_nat(pc), n, Target.inc.bounded(pc, U32.to_nat(pc), n, {==}, go, fit), go), tail),
        (one.count(stack), {==}))
    case Some{R.IAssert{tag}}:
      +go = edges
      assert(R.assert.ok(tag, prev, c), pc, caps, stack, seen, out, n,
        Target.below((pc + 1 : U32), 1n+U32.to_nat(pc), n, Target.inc.bounded(pc, U32.to_nat(pc), n, {==}, go, fit), go), tail)

def grows.at.most(+old: Nat, +new: Nat, +k: Nat, small: N.le(new, 2n+old)) ->
    N.le(1n+Nat.add(new, twice(k)), 1n+Nat.add(old, twice(1n+k))):
  %Equal.sym(Nat, twice(1n+k), 2n+twice(k), twice.next(k)) : N.le(1n+Nat.add(new, twice(k)), 1n+Nat.add(old, _))
  %Equal.sym(Nat, Nat.add(old, 2n+twice(k)), 1n+Nat.add(old, 1n+twice(k)), N.add_succ(old, 1n+twice(k))) :
    N.le(1n+Nat.add(new, twice(k)), 1n+_)
  %Equal.sym(Nat, Nat.add(old, 1n+twice(k)), 1n+Nat.add(old, twice(k)), N.add_succ(old, twice(k))) :
    N.le(1n+Nat.add(new, twice(k)), 2n+_)
  N.succ_le_succ(Nat.add(new, twice(k)), Nat.add(2n+old, twice(k)), N.add_le_add_right(new, 2n+old, twice(k), small))

def Drops(+new: R.Cl, +n: Nat, +old: Nat) -> Data:
  +Sigma<Pending(new, n), _ => N.le(1n+credit(n, new), old)>

def valid(+new: R.Cl, +n: Nat, +old: Nat, proof: Drops(new, n, old)) -> Pending(new, n):
  (pending, _) = proof
  pending

def less(+new: R.Cl, +n: Nat, +old: Nat, proof: Drops(new, n, old)) -> N.le(1n+credit(n, new), old):
  (_, drop) = proof
  drop

def fresh.less(+new: R.Cl, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>, +n: Nat, +k: Nat,
    +debit: {Budget.free(n, seen) == 1n+k : Nat}, +written: R.Trie<Unit>, exact: {Budget.free(n, written) == k : Nat},
    raised: Raised(new, tail, written, n)) -> Drops(new, n, 1n+Nat.add(count(tail), twice(Budget.free(n, seen)))):
  match new:
    case R.Cl{+stack, +now, _}:
      (valid, (bound, eq)) = raised
      (valid, (
        %Equal.sym(R.Trie<Unit>, now, written, eq) : N.le(1n+Nat.add(count(stack), twice(Budget.free(n, _))), 1n+Nat.add(count(tail), twice(Budget.free(n, seen))));
        %Equal.sym(Nat, Budget.free(n, written), k, exact) : N.le(1n+Nat.add(count(stack), twice(_)), 1n+Nat.add(count(tail), twice(Budget.free(n, seen))));
        %Equal.sym(Nat, Budget.free(n, seen), 1n+k, debit) : N.le(1n+Nat.add(count(stack), twice(k)), 1n+Nat.add(count(tail), twice(_)));
        grows.at.most(count(tail), count(stack), k, bound)))

def round(hit: Bool, +xs: List<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>,
    +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +limit: Nat, +fit: N.le(W.length(xs), limit), +high: N.le(limit, U32.to_nat(4294967295)),
    +edges: Target.Program(xs, 0n, W.length(xs)),
    +live: Target.At(W.length(xs), pc), tail: Live(stack, W.length(xs)), hit_eq: {Budget.marked(seen, pc) == hit : Bool}) ->
    Drops(R.close.seen(hit, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, caps, stack, seen, out, pos, prev, next),
      W.length(xs), 1n+Nat.add(count(stack), twice(Budget.free(W.length(xs), seen)))):
  match hit:
    case True{}:
      (tail, N.le_refl(1n+Nat.add(count(stack), twice(Budget.free(W.length(xs), seen)))))
    case False{}:
      +n = W.length(xs)
      +written = R.trie.set(Unit, seen, pc, Unit{})
      +k = Budget.free(n, written)
      +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
      +op = R.trie.at(R.Inst, prog, pc)
      +small = N.lt_of_lt_of_le(U32.to_nat(pc), n, limit, live, fit)
      +debit = Equal.trans(Nat, Budget.free(n, seen), Budget.bump(Nat.is_lt(U32.to_nat(pc), n), k), 1n+k,
        Budget.visit.bounded(n, seen, pc, limit, fit, small, high, hit_eq),
        Equal.cong(Bool, Nat, b => Budget.bump(b, k), Nat.is_lt(U32.to_nat(pc), n), True{}, live))
      fresh.less(R.close.inst(op, pc, caps, stack, written, out, pos, prev, next), stack, seen, n, k, debit, written, {==},
        expand(op, pc, caps, stack, written, out, pos, prev, next, n, N.lt_of_le_of_lt(n, limit, L.pow2(32n), fit, Trie.room(limit, high)),
          Target.trie.bounded(xs, pc, limit, fit, high, live, edges), tail))

def finish(fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, st: R.Cl) -> R.Cl:
  match fuel:
    case 0n:
      st
    case 1n+f:
      match st:
        case R.Cl{Nil{}, seen, out}:
          R.Cl{Nil{}, seen, out}
        case R.Cl{Con{h, tail}, seen, out}:
          finish(f, prog, pos, prev, next, R.close.step(h, tail, seen, out, prog, pos, prev, next))

def waiting(st: R.Cl) -> List<&2, R.Th>:
  R.Cl{stack, _, _} = st
  stack

def output(st: R.Cl) -> List<&2, R.Th>:
  R.Cl{_, _, out} = st
  List.reverse(&2, R.Th, out)

def finish.out(fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl) ->
    {output(finish(fuel, prog, pos, prev, next, st)) == R.close(fuel, prog, pos, prev, next, st) : List<&2, R.Th>}:
  match fuel st:
    case 0n R.Cl{_, _, _}:
      {==}
    case 1n+_ R.Cl{Nil{}, _, _}:
      {==}
    case 1n+f R.Cl{Con{h, tail}, seen, out}:
      finish.out(f, prog, pos, prev, next, R.close.step(h, tail, seen, out, prog, pos, prev, next))

def empty.bounded(fuel: Nat, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl,
    +limit: Nat, +fit: N.le(W.length(xs), limit), +high: N.le(limit, U32.to_nat(4294967295)), +edges: Target.Program(xs, 0n, W.length(xs)),
    pending: Pending(st, W.length(xs)), budget: N.le(credit(W.length(xs), st), fuel)) ->
    {waiting(finish(fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next, st)) == Nil{} : List<&2, R.Th>}:
  match fuel st:
    case 0n R.Cl{Nil{}, _, _}:
      {==}
    case 0n R.Cl{Con{h, tail}, _, _}:
      Empty.absurd({Con{h, tail} == Nil{} : List<&2, R.Th>}, Budget.impossible(Equal.sym(Bool, False{}, True{}, budget)))
    case 1n+_ R.Cl{Nil{}, _, _}:
      {==}
    case 1n+ +f R.Cl{Con{R.Th{+pc, +caps}, +tail}, +seen, +out}:
      (+head, +rest) = pending
      +n = W.length(xs)
      +nextstate = R.close.step(R.Th{pc, caps}, tail, seen, out, R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next)
      +b : Nat = 1n+Nat.add(count(tail), twice(Budget.free(n, seen)))
      +drop = round(Budget.marked(seen, pc), xs, pc, caps, tail, seen, out, pos, prev, next, limit, fit, high, edges, head, rest, {==})
      +small = N.le_trans(1n+credit(n, nextstate), b, 1n+f, less(nextstate, n, b, drop), budget)
      empty.bounded(f, xs, pos, prev, next, nextstate, limit, fit, high, edges, valid(nextstate, n, b, drop), small)

def empty(+fuel: Nat, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl,
    fit: N.le(W.length(xs), 32n), edges: Target.Program(xs, 0n, W.length(xs)), pending: Pending(st, W.length(xs)),
    budget: N.le(credit(W.length(xs), st), fuel)) ->
    {waiting(finish(fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next, st)) == Nil{} : List<&2, R.Th>}:
  empty.bounded(fuel, xs, pos, prev, next, st, 32n, fit, {==}, edges, pending, budget)

def triple(+n: Nat) -> {Nat.mul(3n, n) == Nat.add(n, twice(n)) : Nat}:
  Equal.cong(Nat, Nat, p => Nat.add(n, Nat.add(n, p)), Nat.add(n, 0n), n, N.add_zero(n))

def slack(+n: Nat) -> {Nat.add(Nat.add(n, 2n), twice(n)) == Nat.add(Nat.mul(3n, n), 2n) : Nat}:
  +total = Nat.mul(3n, n)
  Equal.trans(Nat, Nat.add(Nat.add(n, 2n), twice(n)), 2n+Nat.add(n, twice(n)), Nat.add(total, 2n),
    Equal.cong(Nat, Nat, p => Nat.add(p, twice(n)), Nat.add(n, 2n), 2n+n, N.add_comm(n, 2n)),
    Equal.trans(Nat, 2n+Nat.add(n, twice(n)), 2n+total, Nat.add(total, 2n),
      Equal.cong(Nat, Nat, p => 2n+p, Nat.add(n, twice(n)), total, Equal.sym(Nat, total, Nat.add(n, twice(n)), triple(n))),
      N.add_comm(2n, total)))

def seed.credit(+n: Nat, +seeds: List<&2, R.Th>, size: N.le(count(seeds), Nat.add(n, 2n))) ->
    N.le(credit(n, R.Cl{seeds, R.TTip{}, Nil{}}), Nat.add(Nat.mul(3n, n), 2n)):
  %Equal.sym(Nat, Budget.free(n, R.TTip{}), n, Budget.initial(n)) :
    N.le(Nat.add(count(seeds), twice(_)), Nat.add(Nat.mul(3n, n), 2n))
  %slack(n) : N.le(Nat.add(count(seeds), twice(n)), _)
  N.add_le_add_right(count(seeds), Nat.add(n, 2n), twice(n), size)

# The production fuel exhausts every in-range seed list of size at most n+2.
def seeded.bounded(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    +limit: Nat, fit: N.le(W.length(xs), limit), high: N.le(limit, U32.to_nat(4294967295)),
    edges: Target.Program(xs, 0n, W.length(xs)), valid: Live(seeds, W.length(xs)),
    size: N.le(count(seeds), Nat.add(W.length(xs), 2n))) ->
    {waiting(finish(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
      R.Cl{seeds, R.TTip{}, Nil{}})) == Nil{} : List<&2, R.Th>}:
  +n = W.length(xs)
  empty.bounded(Nat.add(Nat.mul(3n, n), 2n), xs, pos, prev, next, R.Cl{seeds, R.TTip{}, Nil{}}, limit, fit, high, edges, valid, seed.credit(n, seeds, size))

def seeded(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    fit: N.le(W.length(xs), 32n), edges: Target.Program(xs, 0n, W.length(xs)), valid: Live(seeds, W.length(xs)),
    size: N.le(count(seeds), Nat.add(W.length(xs), 2n))) ->
    {waiting(finish(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
      R.Cl{seeds, R.TTip{}, Nil{}})) == Nil{} : List<&2, R.Th>}:
  seeded.bounded(xs, pos, prev, next, seeds, 32n, fit, {==}, edges, valid, size)
