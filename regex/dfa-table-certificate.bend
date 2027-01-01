import Base
import ./regex.bend as R
import ./dfa-array-proof.bend as A
import ./dfa-cache-proof.bend as C
import ./dfa-column-proof.bend as Col
import ./dfa-learn-proof.bend as Learn
import ./dfa-table-proof.bend as Table
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# A pointwise table proof is a function and cannot be duplicated in Bend.
# Carry the derivation as Data so a read and the following round can both
# obtain evidence for the same cache. This log is only used in proofs.
type History is Data:
  EmptyTable{}
  Learned{prev: History, a: T.Tree<R.Sk>, tab: T.Tree<U32>, n: U32, row: U32, c: U32, dst: U32}

def step(+a: T.Tree<R.Sk>, +row: U32, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat) -> R.Dt:
  R.dfa.go(prog, fuel, T.read(R.Sk, a, row), Some{Chr{c}})

def after(+a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +row: U32, +c: U32, +dst: U32, +prog: R.Trie<R.Inst>, +fuel: Nat) -> T.Tree<U32>:
  Learn.table.set(U32.is_lt(c, 128), tab, Col.offset(row, c), R.dfa.entry(R.dt.hit(step(a, row, c, prog, fuel)), dst))

def Update(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +tab: T.Tree<U32>, +s: T.Tree<U32>, +d: Nat, +n: U32, +m: U32,
    +row: U32, +c: U32, +dst: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Data:
  +Sigma<{s == after(a, tab, row, c, dst, prog, fuel) : T.Tree<U32>}, _ =>
  +Sigma<A.Shape(U32, Nat.add(d, 7n), tab), _ =>
  +Sigma<N.lt(Nat.add(d, 7n), 32n), _ =>
  +Sigma<N.lt(U32.to_nat(row), L.pow2(d)), _ =>
  +Sigma<N.lt(U32.to_nat(row), U32.to_nat(n)), _ =>
  +Sigma<N.le(U32.to_nat(n), U32.to_nat(m)), _ =>
  +Sigma<C.ReadFrame(a, b, n), _ =>
    Learn.LiveCell(U32.is_ne(dst, R.seed.id()), b, U32.to_nat(m), Learn.target(step(a, row, c, prog, fuel), wb, c), dst)>>>>>>>

def Sound(+log: History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Data:
  match log:
    case EmptyTable{}:
      {tab == A.fill(U32, Nat.add(d, 7n), 0) : T.Tree<U32>}
    case Learned{+prev, +old, +before, +m, +row, +c, +dst}:
      +Sigma<Sound(prev, old, before, d, m, prog, fuel, wb), _ => Update(old, a, before, tab, d, m, n, row, c, dst, prog, fuel, wb)>

def table.update(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +tab: T.Tree<U32>, +s: T.Tree<U32>, +d: Nat, +n: U32, +m: U32,
    +row: U32, +c: U32, +dst: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    new: Update(a, b, tab, s, d, n, m, row, c, dst, prog, fuel, wb), old: Table.Table(a, tab, d, n, prog, fuel, wb)) ->
    Table.Table(b, s, d, m, prog, fuel, wb):
  (eq, (shape, (dep, (fit, (+live, (+grow, (+frame, next))))))) = new
  %Equal.sym(T.Tree<U32>, s, after(a, tab, row, c, dst, prog, fuel), eq) : Table.Table(b, _, d, m, prog, fuel, wb)
  Table.preserve.table(a, b, tab, d, n, m, prog, fuel, wb, row, c, dst, shape, dep, fit, live, grow, frame, old, next)

def table(+log: History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    sound: Sound(log, a, tab, d, n, prog, fuel, wb)) -> Table.Table(a, tab, d, n, prog, fuel, wb):
  match log:
    case EmptyTable{}:
      %Equal.sym(T.Tree<U32>, tab, A.fill(U32, Nat.add(d, 7n), 0), sound) : Table.Table(a, _, d, n, prog, fuel, wb)
      Table.initial(a, d, Nat.add(d, 7n), n, prog, fuel, wb)
    case Learned{+prev, +old, +before, +m, +row, +c, +dst}:
      (older, update) = sound
      table.update(old, a, before, tab, d, m, n, row, c, dst, prog, fuel, wb, update,
        table(prev, old, before, d, m, prog, fuel, wb, older))
