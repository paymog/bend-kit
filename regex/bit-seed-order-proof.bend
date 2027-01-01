import Base
import ./regex.bend as R
import ./closure-observe-proof.bend as O
import ./closure-graph-proof.bend as G
import ./closure-size-proof.bend as Size
import ./closure-drain-proof.bend as Drain
import ./closure-range-proof.bend as Range
import ./emit-target-proof.bend as Target
import ./scan-successor-proof.bend as Scan
import ./scan-member-proof.bend as ScanMember
import ./closure-coverage-proof.bend as C
import ./bit-scan-proof.bend as Bit
import bend-mathlib@0.8.0.0/nat.bend as N

def has(+pc: U32, xs: List<&2, U32>) -> Bool:
  List.contains(~U32, ~U32.is_eq, xs, pc)

def cons.if(hit: Bool, +tail: Bool) -> {List.any.if(_ => tail, hit) == (hit || tail) : Bool}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def cons(+p: U32, +q: U32, +xs: List<&2, U32>) -> {has(p, q <> xs) == (U32.is_eq(q, p) || has(p, xs)) : Bool}:
  cons.if(U32.is_eq(q, p), has(p, xs))

def or.swap(a: Bool, +b: Bool) -> {(a || b) == (b || a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def reverse(xs: List<&2, U32>, +acc: List<&2, U32>, +p: U32) ->
    {has(p, List.reverse.go(&2, U32, xs, acc)) == (has(p, xs) || has(p, acc)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +tail}:
      +a = U32.is_eq(h, p)
      +b = has(p, tail)
      +c = has(p, acc)
      %Equal.sym(Bool, has(p, h <> tail), (a || b), cons(p, h, tail)) : {has(p, List.reverse.go(&2, U32, tail, h <> acc)) == (_ || c) : Bool}
      %Equal.sym(Bool, has(p, List.reverse.go(&2, U32, tail, h <> acc)), (b || has(p, h <> acc)), reverse(tail, h <> acc, p)) :
        {_ == ((a || b) || c) : Bool}
      %Equal.sym(Bool, has(p, h <> acc), (a || c), cons(p, h, acc)) : {(b || _) == ((a || b) || c) : Bool}
      Equal.trans(Bool, (b || (a || c)), ((b || a) || c), ((a || b) || c),
        Equal.sym(Bool, ((b || a) || c), (b || (a || c)), O.assoc(b, a, c)),
        Equal.cong(Bool, Bool, x => x || c, (b || a), (a || b), or.swap(b, a)))

def reversed(+xs: List<&2, R.Th>, +p: U32) ->
    {has(p, R.vm.pcs(List.reverse(&2, R.Th, xs))) == has(p, R.vm.pcs(xs)) : Bool}:
  +a = R.vm.pcs(xs)
  %Equal.sym(List<&2, U32>, R.vm.pcs(List.reverse(&2, R.Th, xs)), List.reverse(&2, U32, a), G.reverse.map(xs, Nil{})) :
    {has(p, _) == has(p, a) : Bool}
  Equal.trans(Bool, has(p, List.reverse(&2, U32, a)), (has(p, a) || False{}), has(p, a), reverse(a, Nil{}, p), O.right.false(has(p, a)))

def inserted(xs: List<&2, U32>, +p: U32) ->
    {has(p, R.vm.pcs(R.dk.ths(xs))) == (U32.is_eq(0, p) || has(p, xs)) : Bool}:
  match xs:
    case Nil{}:
      cons(p, 0, Nil{})
    case Con{+h, +tail}:
      +a = U32.is_eq(h, p)
      +b = U32.is_eq(0, p)
      +c = has(p, tail)
      %Equal.sym(Bool, has(p, h <> tail), (a || c), cons(p, h, tail)) : {has(p, h <> R.vm.pcs(R.dk.ths(tail))) == (b || _) : Bool}
      %Equal.sym(Bool, has(p, h <> R.vm.pcs(R.dk.ths(tail))), (a || has(p, R.vm.pcs(R.dk.ths(tail)))), cons(p, h, R.vm.pcs(R.dk.ths(tail)))) :
        {_ == (b || (a || c)) : Bool}
      %Equal.sym(Bool, has(p, R.vm.pcs(R.dk.ths(tail))), (b || c), inserted(tail, p)) : {(a || _) == (b || (a || c)) : Bool}
      Equal.trans(Bool, (a || (b || c)), ((a || b) || c), (b || (a || c)),
        Equal.sym(Bool, ((a || b) || c), (a || (b || c)), O.assoc(a, b, c)), ScanMember.reorder(b, a, c))

def dfa(sc: R.Sc) -> List<&2, R.Th>:
  R.dk.ths(R.dt.pcs(R.dt.of(sc)))

def bit(sc: R.Sc) -> List<&2, R.Th>:
  R.Th{0, Nil{}} <> Scan.items(sc)

def membership(sc: R.Sc, +p: U32) -> {has(p, R.vm.pcs(dfa(sc))) == has(p, R.vm.pcs(bit(sc))) : Bool}:
  match sc:
    case R.Sc{+items, _, _}:
      +a = R.vm.pcs(items)
      +b = R.vm.pcs(List.reverse(&2, R.Th, items))
      %Equal.sym(Bool, has(p, 0 <> a), (U32.is_eq(0, p) || has(p, a)), cons(p, 0, a)) : {has(p, R.vm.pcs(R.dk.ths(b))) == _ : Bool}
      %reversed(items, p) : {has(p, R.vm.pcs(R.dk.ths(b))) == (U32.is_eq(0, p) || _) : Bool}
      inserted(b, p)

def dfa.live(pcs: List<&2, U32>, +n: Nat, live: Range.Live(pcs, n), zero: Target.At(n, 0)) -> Drain.Live(R.dk.ths(pcs), n):
  match pcs:
    case Nil{}:
      (zero, Unit{})
    case Con{_, tail}:
      (head, rest) = live
      (head, dfa.live(tail, n, rest, zero))

def dfa.count(pcs: List<&2, U32>) -> {Drain.count(R.dk.ths(pcs)) == 1n+Size.len(pcs) : Nat}:
  match pcs:
    case Nil{}:
      {==}
    case Con{_, +tail}:
      Equal.cong(Nat, Nat, k => 1n+k, Drain.count(R.dk.ths(tail)), 1n+Size.len(tail), dfa.count(tail))

def count.reverse(+xs: List<&2, R.Th>) ->
    {Size.len(R.vm.pcs(List.reverse(&2, R.Th, xs))) == Drain.count(xs) : Nat}:
  +a = R.vm.pcs(xs)
  %Equal.sym(List<&2, U32>, R.vm.pcs(List.reverse(&2, R.Th, xs)), List.reverse(&2, U32, a), G.reverse.map(xs, Nil{})) :
    {Size.len(_) == Drain.count(xs) : Nat}
  Equal.trans(Nat, Size.len(List.reverse(&2, U32, a)), Nat.add(Size.len(a), 0n), Drain.count(xs), Size.reverse.len(a, Nil{}),
    Equal.trans(Nat, Nat.add(Size.len(a), 0n), Size.len(a), Drain.count(xs), N.add_zero(Size.len(a)), Size.pc.len(xs)))

def dfa.same.count(sc: R.Sc) -> {Drain.count(dfa(sc)) == Drain.count(bit(sc)) : Nat}:
  match sc:
    case R.Sc{+items, _, _}:
      +pcs = R.vm.pcs(List.reverse(&2, R.Th, items))
      Equal.trans(Nat, Drain.count(R.dk.ths(pcs)), 1n+Size.len(pcs), 1n+Drain.count(items), dfa.count(pcs),
        Equal.cong(Nat, Nat, n => 1n+n, Size.len(pcs), Drain.count(items), count.reverse(items)))

def Budget(+seeds: List<&2, R.Th>, +n: Nat) -> Data:
  +Sigma<Drain.Live(seeds, n), _ => N.le(Drain.count(seeds), Nat.add(n, 2n))>

def bit.size(+v: Nat, +n: Nat, small: N.le(v, n)) -> N.le(1n+v, Nat.add(n, 2n)):
  N.le_trans(1n+v, 1n+n, Nat.add(n, 2n), N.succ_le_succ(v, n, small),
    (%Equal.sym(Nat, Nat.add(n, 2n), 2n+n, N.add_comm(n, 2n)) : N.le(1n+n, _); N.le_add_left(1n+n, 1n)))

def bit.budget(sc: R.Sc, +n: Nat, zero: Target.At(n, 0), out: Scan.Scan(sc, n, n)) -> Budget(bit(sc), n):
  match sc:
    case R.Sc{+items, _, _}:
      (live, small) = out
      ((zero, live), bit.size(Drain.count(items), n, small))

def dfa.budget(sc: R.Sc, +n: Nat, +zero: Target.At(n, 0), +out: Scan.Scan(sc, n, n)) -> Budget(dfa(sc), n):
  match sc:
    case R.Sc{+items, +best, +stop}:
      (live, small) = out
      +st : R.Sc = R.Sc{items, best, stop}
      +ts = List.reverse(&2, R.Th, items)
      (dfa.live(R.vm.pcs(ts), n, Range.of.threads(ts, n, Scan.reverse(items, Nil{}, n, live, Unit{})), zero),
        (%Equal.sym(Nat, Drain.count(dfa(st)), Drain.count(bit(st)), dfa.same.count(st)) : N.le(_, Nat.add(n, 2n));
          bit.size(Drain.count(items), n, small)))

def dfa.to.bit(+ctx: C.Context, +p: U32, +sc: R.Sc, +q: O.Query, found: O.AtSeed(ctx, p, dfa(sc), q)) -> O.AtSeed(ctx, p, bit(sc), q):
  (+seed, (member, yes)) = found
  (seed, ((%membership(sc, seed) : {_ == True{} : Bool}; member), yes))

def bit.to.dfa(+ctx: C.Context, +p: U32, +sc: R.Sc, +q: O.Query, found: O.AtSeed(ctx, p, bit(sc), q)) -> O.AtSeed(ctx, p, dfa(sc), q):
  (+seed, (member, yes)) = found
  (seed, (Equal.trans(Bool, has(seed, R.vm.pcs(dfa(sc))), has(seed, R.vm.pcs(bit(sc))), True{}, membership(sc, seed), member), yes))

def closure.to.bit(+ctx: C.Context, +p: U32, +sc: R.Sc, +q: O.Query, +code: C.Code(ctx), bound: Budget(dfa(sc), C.size(ctx)),
    target: Budget(bit(sc), C.size(ctx)), yes: O.AtClosure(ctx, p, dfa(sc), q)) -> O.AtClosure(ctx, p, bit(sc), q):
  (source, _) = bound
  (live, fuel) = target
  O.single.to.multi(ctx, p, bit(sc), q, code, live, fuel, dfa.to.bit(ctx, p, sc, q, O.multi.to.single(ctx, p, dfa(sc), q, code, source, yes)))

def closure.to.dfa(+ctx: C.Context, +p: U32, +sc: R.Sc, +q: O.Query, +code: C.Code(ctx), bound: Budget(dfa(sc), C.size(ctx)),
    target: Budget(bit(sc), C.size(ctx)), yes: O.AtClosure(ctx, p, bit(sc), q)) -> O.AtClosure(ctx, p, dfa(sc), q):
  (live, fuel) = bound
  (source, _) = target
  O.single.to.multi(ctx, p, dfa(sc), q, code, live, fuel, bit.to.dfa(ctx, p, sc, q, O.multi.to.single(ctx, p, bit(sc), q, code, source, yes)))

# Boolean observations do not depend on reversal or where the fresh seed is put.
def closure.agrees(+ctx: C.Context, +p: U32, +sc: R.Sc, +q: O.Query, +code: C.Code(ctx),
    +dfa_ok: Budget(dfa(sc), C.size(ctx)), +bit_ok: Budget(bit(sc), C.size(ctx))) ->
    {O.observed(O.pcs(ctx, p, dfa(sc)), O.prog(ctx), q) == O.observed(O.pcs(ctx, p, bit(sc)), O.prog(ctx), q) : Bool}:
  Bit.iff.with(Unit, O.observed(O.pcs(ctx, p, dfa(sc)), O.prog(ctx), q), O.observed(O.pcs(ctx, p, bit(sc)), O.prog(ctx), q), Unit{},
    _ => yes => closure.to.bit(ctx, p, sc, q, code, dfa_ok, bit_ok, yes),
    _ => yes => closure.to.dfa(ctx, p, sc, q, code, dfa_ok, bit_ok, yes))

def initial.budget(+n: Nat, +zero: Target.At(n, 0)) -> Budget(R.dk.ths(Nil{}), n):
  bit.budget(R.Sc{Nil{}, None{}, False{}}, n, zero, (Unit{}, N.zero_le(n)))
