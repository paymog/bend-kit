import Base
import ./regex.bend as R
import ./closure-drain-proof.bend as Drain
import ./closure-size-proof.bend as Size
import ./closure-range-proof.bend as Range
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import ./closure-coverage-proof.bend as C
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def reverse(xs: List<&2, R.Th>, +acc: List<&2, R.Th>, +n: Nat, live: Drain.Live(xs, n), done: Drain.Live(acc, n)) ->
    Drain.Live(List.reverse.go(&2, R.Th, xs, acc), n):
  match xs:
    case Nil{}:
      done
    case Con{R.Th{+pc, +caps}, t}:
      (head, tail) = live
      reverse(t, R.Th{pc, caps} <> acc, n, tail, (head, done))

def raw(st: R.Cl) -> List<&2, R.Th>:
  R.Cl{_, _, out} = st
  out

def assertion(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +out: List<&2, R.Th>, +n: Nat, live: Drain.Live(out, n)) ->
    Drain.Live(raw(R.close.assert(ok, pc, caps, stack, seen, out)), n):
  match ok:
    case True{}:
      live
    case False{}:
      live

def emit(op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +out: List<&2, R.Th>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +n: Nat,
    head: Target.At(n, pc), live: Drain.Live(out, n)) ->
    Drain.Live(raw(R.close.inst(op, pc, caps, stack, seen, out, pos, prev, next)), n):
  match op:
    case None{}:
      live
    case Some{R.IJmp{_}}:
      live
    case Some{R.ISplit{_, _}}:
      live
    case Some{R.ISave{_}}:
      live
    case Some{R.IAssert{tag}}:
      assertion(R.assert.ok(tag, prev, next), pc, caps, stack, seen, out, n, live)
    case Some{R.ISet{_, _}}:
      (head, live)
    case Some{R.IMatch{}}:
      (head, live)

def raised.pending(+st: R.Cl, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +n: Nat, proof: Drain.Raised(st, stack, seen, n)) ->
    Drain.Pending(st, n):
  match st:
    case R.Cl{_, _, _}:
      (pending, _) = proof
      pending

def closure.step(visited: Bool, +xs: List<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +code: C.Bounded<xs>, +head: Target.At(W.length(xs), pc),
    waiting: Drain.Live(stack, W.length(xs)), written: Drain.Live(out, W.length(xs))) ->
    +Sigma<Drain.Pending(R.close.seen(visited, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, caps, stack, seen, out, pos, prev, next), W.length(xs)),
      _ => Drain.Live(raw(R.close.seen(visited, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, caps, stack, seen, out, pos, prev, next)), W.length(xs))>:
  match visited:
    case True{}:
      (waiting, written)
    case False{}:
      +n = W.length(xs)
      +op = R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc)
      +seen1 = R.trie.set(Unit, seen, pc, Unit{})
      +new = R.close.inst(op, pc, caps, stack, seen1, out, pos, prev, next)
      pending = raised.pending(new, stack, seen1, n, Drain.expand(op, pc, caps, stack, seen1, out, pos, prev, next, n,
        C.bounded.room(xs, code), C.bounded.lookup(xs, pc, code, head), waiting))
      (pending, emit(op, pc, caps, stack, seen1, out, pos, prev, next, n, head, written))

def closure.recur(+st: R.Cl, +n: Nat, -goal: Data,
    proof: +Sigma<Drain.Pending(st, n), _ => Drain.Live(raw(st), n)>,
    recur: Drain.Pending(st, n) -> Drain.Live(raw(st), n) -> goal) -> goal:
  (waiting, written) = proof
  recur(waiting, written)

def closure.bounded(fuel: Nat, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl,
    +code: C.Bounded<xs>, waiting: Drain.Pending(st, W.length(xs)),
    written: Drain.Live(raw(st), W.length(xs))) ->
    Drain.Live(R.close(fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next, st), W.length(xs)):
  match fuel st:
    case 0n R.Cl{_, _, out}:
      reverse(out, Nil{}, W.length(xs), written, Unit{})
    case 1n+_ R.Cl{Nil{}, _, out}:
      reverse(out, Nil{}, W.length(xs), written, Unit{})
    case 1n+f R.Cl{Con{R.Th{+pc, +caps}, +stack}, +seen, +out}:
      (head, tail) = waiting
      +visited = Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc))
      +new = R.close.seen(visited, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, caps, stack, seen, out, pos, prev, next)
      closure.recur(new, W.length(xs),
        Drain.Live(R.close(f, R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next, new), W.length(xs)),
        closure.step(visited, xs, pc, caps, stack, seen, out, pos, prev, next, code, head, tail, written),
        pending => emitted => closure.bounded(f, xs, pos, prev, next, new, code, pending, emitted))

def closure(+fuel: Nat, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl,
    fit: N.le(W.length(xs), 32n), edges: Target.Program(xs, 0n, W.length(xs)), waiting: Drain.Pending(st, W.length(xs)),
    written: Drain.Live(raw(st), W.length(xs))) ->
    Drain.Live(R.close(fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next, st), W.length(xs)):
  closure.bounded(fuel, xs, pos, prev, next, st, C.bounded.small(xs, fit, edges), waiting, written)

def items(st: R.Sc) -> List<&2, R.Th>:
  R.Sc{xs, _, _} = st
  xs

def Keeps(+st: R.Sc, +n: Nat, +old: Nat) -> Data:
  +Sigma<Drain.Live(items(st), n), _ => N.le(Drain.count(items(st)), 1n+old)>

def stays(+list: List<&2, R.Th>, +n: Nat, live: Drain.Live(list, n)) -> Keeps(R.Sc{list, None{}, False{}}, n, Drain.count(list)):
  (live, N.le_add_left(Drain.count(list), 1n))

def scan.set(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +list: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +n: Nat, next: Target.At(n, (pc + 1 : U32)), live: Drain.Live(list, n)) -> Keeps(R.scan.set(ok, pc, caps, list, best), n, Drain.count(list)):
  match ok:
    case True{}:
      ((next, live), N.le_refl(1n+Drain.count(list)))
    case False{}:
      stays(list, n, live)

def scan.char(c: Maybe<&2, Char>, +neg: Bool, +set: List<&2, R.Item>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>,
    +list: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +n: Nat, next: Target.At(n, (pc + 1 : U32)), live: Drain.Live(list, n)) ->
    Keeps(R.scan.char(c, neg, set, pc, caps, list, best), n, Drain.count(list)):
  match c:
    case None{}:
      stays(list, n, live)
    case Some{Chr{x}}:
      scan.set(Bool.xor(neg, R.items.has(set, x)), pc, caps, list, best, n, next, live)

def scan.hit(any: Bool, +caps: List<&2, Maybe<&2, U32>>, +list: List<&2, R.Th>, +n: Nat, live: Drain.Live(list, n)) ->
    Keeps(R.scan.hit(any, caps, list), n, Drain.count(list)):
  match any:
    case True{}:
      (Unit{}, N.zero_le(1n+Drain.count(list)))
    case False{}:
      stays(list, n, live)

def scan.inst(op: Maybe<&2, R.Inst>, +c: Maybe<&2, Char>, +any: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>,
    +list: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +n: Nat, fit: N.lt(n, L.pow2(32n)),
    edges: Target.Lookup(op, U32.to_nat(pc), n), live: Drain.Live(list, n)) -> Keeps(R.scan.inst(op, c, any, pc, caps, list, best), n, Drain.count(list)):
  match op:
    case Some{R.ISet{neg, set}}:
      scan.char(c, neg, set, pc, caps, list, best, n, Range.inc.bounded(pc, n, fit, edges), live)
    case Some{R.IMatch{}}:
      scan.hit(any, caps, list, n, live)
    case Some{R.IJmp{_}}:
      stays(list, n, live)
    case Some{R.ISplit{_, _}}:
      stays(list, n, live)
    case Some{R.ISave{_}}:
      stays(list, n, live)
    case Some{R.IAssert{_}}:
      stays(list, n, live)
    case None{}:
      stays(list, n, live)

def scan.step(stop: Bool, +xs: List<&2, R.Inst>, +c: Maybe<&2, Char>, +any: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>,
    +list: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +code: C.Bounded<xs>,
    head: Target.At(W.length(xs), pc), live: Drain.Live(list, W.length(xs))) ->
    Keeps(R.scan.go(stop, R.Th{pc, caps}, R.trie.from(R.Inst, xs, 0, R.TTip{}), c, any, list, best), W.length(xs), Drain.count(list)):
  match stop:
    case True{}:
      stays(list, W.length(xs), live)
    case False{}:
      scan.inst(R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc), c, any, pc, caps, list, best, W.length(xs),
        C.bounded.room(xs, code), C.bounded.lookup(xs, pc, code, head), live)

def Scan(+st: R.Sc, +n: Nat, +limit: Nat) -> Data:
  +Sigma<Drain.Live(items(st), n), _ => N.le(Drain.count(items(st)), limit)>

def scan.bound.next(+out: R.Sc, +next: R.Sc, +n: Nat, +a: Nat, +b: Nat,
    grow: N.le(Drain.count(items(next)), 1n+b), result: Scan(out, n, Nat.add(a, Drain.count(items(next))))) ->
    Scan(out, n, 1n+Nat.add(a, b)):
  (out_live, size) = result
  +k = Drain.count(items(next))
  +bound = N.add_le_add_left(k, 1n+b, a, grow)
  (out_live, N.le_trans(Drain.count(items(out)), Nat.add(a, k), 1n+Nat.add(a, b), size,
    (%N.add_succ(a, b) : N.le(Nat.add(a, k), _); bound)))

def scan.bound(+out: R.Sc, +next: R.Sc, +n: Nat, +a: Nat, +b: Nat, proof: Keeps(next, n, b),
    recur: Drain.Live(items(next), n) -> Scan(out, n, Nat.add(a, Drain.count(items(next))))) ->
    Scan(out, n, 1n+Nat.add(a, b)):
  (next_live, grow) = proof
  scan.bound.next(out, next, n, a, b, grow, recur(next_live))

def scan(ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +c: Maybe<&2, Char>, +any: Bool, +st: R.Sc,
    +code: C.Bounded<xs>, valid: Drain.Live(ready, W.length(xs)),
    live: Drain.Live(items(st), W.length(xs))) ->
    Scan(R.scan(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), c, any, st), W.length(xs), Nat.add(Drain.count(ready), Drain.count(items(st)))):
  match ready:
    case Nil{}:
      (live, N.le_refl(Drain.count(items(st))))
    case Con{R.Th{+pc, +caps}, +tail}:
      R.Sc{+list, +best, +stop} = st
      (head, rest) = valid
      +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
      +next = R.scan.go(stop, R.Th{pc, caps}, prog, c, any, list, best)
      scan.bound(R.scan(tail, prog, c, any, next), next, W.length(xs), Drain.count(tail), Drain.count(list),
        scan.step(stop, xs, c, any, pc, caps, list, best, code, head, live),
        next_live => scan(tail, xs, c, any, next, code, rest, next_live))

def limit(+st: R.Sc, +n: Nat, +count: Nat, proof: Scan(st, n, Nat.add(count, 0n)), small: N.le(count, n)) -> Scan(st, n, n):
  (live, bound) = proof
  (live, N.le_trans(Drain.count(items(st)), count, n, (%N.add_zero(count) : N.le(Drain.count(items(st)), _); bound), small))

# The scan of a real closure produces at most one in-range successor per instruction.
def successors.bounded(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +any: Bool,
    +seeds: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +code: C.Bounded<xs>,
    +valid: Drain.Live(seeds, W.length(xs))) ->
    Scan(R.scan(R.close(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
        R.Cl{seeds, R.TTip{}, Nil{}}), R.trie.from(R.Inst, xs, 0, R.TTip{}), next, any, R.Sc{Nil{}, best, False{}}),
      W.length(xs), W.length(xs)):
  +fuel = Nat.add(Nat.mul(3n, W.length(xs)), 2n)
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  +st : R.Cl = R.Cl{seeds, R.TTip{}, Nil{}}
  +ready = R.close(fuel, prog, pos, prev, next, st)
  +init : R.Sc = R.Sc{Nil{}, best, False{}}
  limit(R.scan(ready, prog, next, any, init), W.length(xs), Drain.count(ready),
    scan(ready, xs, next, any, init, code, closure.bounded(fuel, xs, pos, prev, next, st, code, valid, Unit{}), Unit{}),
    Size.closed.bounded(xs, pos, prev, next, seeds, code, valid))

def successors(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +any: Bool,
    +seeds: List<&2, R.Th>, fit: N.le(W.length(xs), 32n), edges: Target.Program(xs, 0n, W.length(xs)),
    valid: Drain.Live(seeds, W.length(xs))) ->
    Scan(R.scan(R.close(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
        R.Cl{seeds, R.TTip{}, Nil{}}), R.trie.from(R.Inst, xs, 0, R.TTip{}), next, any, R.Sc{Nil{}, None{}, False{}}),
      W.length(xs), W.length(xs)):
  successors.bounded(xs, pos, prev, next, any, seeds, None{}, C.bounded.small(xs, fit, edges), valid)
