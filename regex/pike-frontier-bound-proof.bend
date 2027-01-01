import Base
import ./regex.bend as R
import ./closure-coverage-proof.bend as C
import ./closure-drain-proof.bend as Drain
import ./scan-successor-proof.bend as Scan
import ./emit-width-proof.bend as W
import ./emit-target-proof.bend as Target
import ./capture-frontier-proof.bend as Frontier
import ./dfa-plain-trace-proof.bend as Plain
import ./pike-ast-invert-proof.bend as Invert
import ./pike-compile-witness-proof.bend as Witness
import ./capture-loop-compiled-proof.bend as Loop
import ./trie-from-proof.bend as Trie
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def bounded(+node: R.Node, +groups: U32, +limit: Nat, +cap: Invert.Capacity<limit>, fit: N.le(Loop.cfuel(R.build(node, groups)), limit)) ->
    C.Bounded<Plain.insts(node)>:
  +xs = Plain.insts(node)
  +n = W.length(xs)
  +short = Witness.size(node, groups, limit, fit)
  C.Bounded{N.le_trans(n, limit, U32.to_nat(4294967295), short, Invert.bound(limit, cap)),
    Target.built.bounded(node, N.lt_of_le_of_lt(n, limit, L.pow2(32n), short, Trie.room(limit, Invert.bound(limit, cap))))}

def Bounds(+xs: List<&2, R.Th>, +n: Nat) -> Data:
  +Sigma<Drain.Live(xs, n), _ => N.le(Drain.count(xs), 1n+n)>

def push.live(xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +n: Nat, valid: Drain.Live(xs, n), zero: Target.At(n, 0)) ->
    Drain.Live(List.append(&2, R.Th, xs, [R.Th{0, init}]), n):
  match xs:
    case Nil{}:
      (zero, Unit{})
    case Con{R.Th{_, _}, tail}:
      (head, rest) = valid
      (head, push.live(tail, init, n, rest, zero))

def push.count(xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {Drain.count(List.append(&2, R.Th, xs, [R.Th{0, init}])) == 1n+Drain.count(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +tail}:
      Equal.cong(Nat, Nat, q => 1n+q, Drain.count(List.append(&2, R.Th, tail, [R.Th{0, init}])), 1n+Drain.count(tail), push.count(tail, init))

def seed(best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +n: Nat,
    valid: Drain.Live(xs, n), small: N.le(Drain.count(xs), n), zero: Target.At(n, 0)) -> Bounds(R.seed(best, xs, init), n):
  match best:
    case None{}:
      (push.live(xs, init, n, valid, zero), (
        %Equal.sym(Nat, Drain.count(List.append(&2, R.Th, xs, [R.Th{0, init}])), 1n+Drain.count(xs), push.count(xs, init)) : N.le(_, 1n+n)
        N.succ_le_succ(Drain.count(xs), n, small)))
    case Some{_}:
      (valid, N.le_trans(Drain.count(xs), n, 1n+n, small, N.le_succ(n)))

def prepared(st: R.Sc, +init: List<&2, Maybe<&2, U32>>) -> List<&2, R.Th>:
  R.Sc{items, best, _} = st
  R.seed(best, List.reverse(&2, R.Th, items), init)

def prepare(st: R.Sc, +init: List<&2, Maybe<&2, U32>>, +n: Nat, proof: Scan.Scan(st, n, n), zero: Target.At(n, 0)) ->
    Bounds(prepared(st, init), n):
  R.Sc{+items, +best, _} = st
  (valid, small) = proof
  seed(best, List.reverse(&2, R.Th, items), init, n, Scan.reverse(items, Nil{}, n, valid, Unit{}),
    (%Equal.sym(Nat, Drain.count(List.reverse(&2, R.Th, items)), Drain.count(items), Frontier.reversed(items)) : N.le(_, n); small), zero)

def drained(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>, +code: C.Bounded<xs>,
    bounds: Bounds(seeds, W.length(xs))) ->
    {Drain.waiting(Drain.finish(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
      R.Cl{seeds, R.TTip{}, Nil{}})) == Nil{} : List<&2, R.Th>}:
  (+valid, small) = bounds
  +n = W.length(xs)
  Drain.seeded.bounded(xs, pos, prev, next, seeds, n, N.le_refl(n), C.bounded.high(xs, code), C.bounded.targets(xs, code), valid,
    N.le_trans(Drain.count(seeds), 1n+n, Nat.add(n, 2n), small, (
      %Equal.sym(Nat, Nat.add(n, 2n), 2n+n, N.add_comm(n, 2n)) : N.le(1n+n, _)
      N.le_succ(1n+n))))
