import Base
import ./regex.bend as R
import ./dfa-array-proof.bend as A
import ./dfa-cache-proof.bend as C
import ./dfa-column-proof.bend as Col
import ./dfa-count-proof.bend as Count
import ./dfa-idle-proof.bend as Idle
import ./dfa-learn-proof.bend as Learn
import ./dfa-table-certificate.bend as Cert
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Ready(+log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +keys: R.Trie<List<&2, R.Ix>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Data:
  +Sigma<A.Shape(R.Sk, d, a), _ =>
  +Sigma<A.Shape(U32, Nat.add(d, 7n), tab), _ =>
  +Sigma<C.Keys(a, U32.to_nat(n), keys), _ =>
  +Sigma<N.le(3n, U32.to_nat(n)), _ =>
  +Sigma<N.le(U32.to_nat(n), U32.to_nat(cap)), _ =>
  +Sigma<Idle.Rows(a), _ => Cert.Sound(log, a, tab, d, n, prog, fuel, wb)>>>>>>

def After(+log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +row: U32, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +ik: R.Ik, -got: R.Dl) -> Type:
  &b: T.Tree<R.Sk> ->
  {Learn.observed(ik, R.dt.hit(Cert.step(a, row, c, prog, fuel)), Col.offset(row, c), U32.is_lt(c, 128), tab, b) == got : R.Dl} &
  Learn.LiveCell(U32.is_ne(R.ik.id(ik), R.seed.id()), b, U32.to_nat(R.ik.n(ik)), Learn.target(Cert.step(a, row, c, prog, fuel), wb, c), R.ik.id(ik)) &
  Ready(Cert.Learned{log, a, tab, n, row, c, R.ik.id(ik)}, b, Cert.after(a, tab, row, c, R.ik.id(ik), prog, fuel),
    d, R.ik.n(ik), cap, R.ik.keys(ik), prog, fuel, wb)

def pack(+log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +row: U32, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +ik: R.Ik, -got: R.Dl,
    shape: A.Shape(U32, Nat.add(d, 7n), tab), tdep: N.lt(Nat.add(d, 7n), 32n), fit: N.lt(U32.to_nat(row), L.pow2(d)),
    live: N.lt(U32.to_nat(row), U32.to_nat(n)), +lower: N.le(3n, U32.to_nat(n)), old_rows: Idle.Rows(a),
    sound: Cert.Sound(log, a, tab, d, n, prog, fuel, wb), counts: Count.Count(n, R.ik.n(ik), cap),
    learned: Learn.Learned(a, d, tab, Nat.add(d, 7n), n, Learn.target(Cert.step(a, row, c, prog, fuel), wb, c), ik,
      R.dt.hit(Cert.step(a, row, c, prog, fuel)), U32.is_lt(c, 128), Col.offset(row, c), got)) ->
    After(log, a, tab, d, n, cap, row, c, prog, fuel, wb, ik, got):
  (+grow, bound) = counts
  (+b, rest) = learned
  (eq, tsh, ssh, keys, +next, rawframe) = rest
  +frame : C.ReadFrame(a, b, n) = rawframe
  +m = R.ik.n(ik)
  new_low = N.le_trans(3n, U32.to_nat(n), U32.to_nat(m), lower, grow)
  rows = Idle.preserve(a, b, n, lower, frame, old_rows)
  updated : Cert.Update(a, b, tab, Cert.after(a, tab, row, c, R.ik.id(ik), prog, fuel), d, n, m, row, c, R.ik.id(ik), prog, fuel, wb) =
    ({==}, (shape, (tdep, (fit, (live, (grow, (frame, next)))))))
  (b, (eq, (next, (ssh, (tsh, (keys, (new_low, (bound, (rows, (sound, updated))))))))))

def learn(+log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +keys: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    dep: N.lt(d, 32n), tdep: N.lt(Nat.add(d, 7n), 32n), +cap.fit: N.le(U32.to_nat(cap), L.pow2(d)),
    +live: N.lt(U32.to_nat(row), U32.to_nat(n)), before: Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb)) ->
    After(log, a, tab, d, n, cap, row, c, prog, fuel, wb,
      R.dfa.ik(R.dt.hit(Cert.step(a, row, c, prog, fuel)), keys, n, cap, Learn.target(Cert.step(a, row, c, prog, fuel), wb, c)),
      R.dfa.learn(Array.get(R.Sk, T.reify(R.Sk, a), row), T.reify(U32, tab), keys, n, row, c, prog, fuel, wb, cap)):
  (sa, (+ta, (index, (lo, (+count, (rows, sound)))))) = before
  +dt = Cert.step(a, row, c, prog, fuel)
  +hit = R.dt.hit(dt)
  +k = Learn.target(dt, wb, c)
  +ik = R.dfa.ik(hit, keys, n, cap, k)
  -got = R.dfa.learn(Array.get(R.Sk, T.reify(R.Sk, a), row), T.reify(U32, tab), keys, n, row, c, prog, fuel, wb, cap)
  fit = N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(n), L.pow2(d), live,
    N.le_trans(U32.to_nat(n), U32.to_nat(cap), L.pow2(d), count, cap.fit))
  pack(log, a, tab, d, n, cap, row, c, prog, fuel, wb, ik, got, ta, tdep, fit, live, lo, rows, sound, Count.count(hit, keys, n, k, cap, count),
    Learn.learn(a, d, tab, Nat.add(d, 7n), keys, n, row, c, prog, fuel, wb, cap, ta, sa, dep, cap.fit, index))
