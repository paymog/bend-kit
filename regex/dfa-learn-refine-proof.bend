import Base
import ./regex.bend as R
import ./dfa-learn-proof.bend as Learn
import ./dfa-learn-round-proof.bend as Round
import ./dfa-loop-state-proof.bend as State
import ./dfa-table-certificate.bend as Cert
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def follow(+f: Nat, got: R.Dl, +s: String, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +x: U32, +p: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc,
    +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32) -> R.Dr:
  R.dfas(1n+f, R.DsTake{}, R.DzL{got}, s, (Array.new(U32, 0n, 0), 0), Array.new(R.Sk, 0n, R.dk.key(0, Nil{})),
    keys, n, i, id, x, p, prog, fuel, wb, lead, asc, am, sets, sk, cap)

def Next(+f: Nat, +log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +s: String, +i: U32, +id: U32, +x: U32, +p: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +ik: R.Ik,
    -got: R.Dr) -> Type:
  &b: T.Tree<R.Sk> ->
  {got == Round.take.next(f, R.dt.hit(Cert.step(a, id, x, prog, fuel)), U32.is_ne(R.ik.id(ik), R.seed.id()), R.ik.id(ik), s,
    T.reify(U32, Cert.after(a, tab, id, x, R.ik.id(ik), prog, fuel)), T.reify(R.Sk, b), R.ik.keys(ik), R.ik.n(ik), i, x, p,
    prog, fuel, wb, lead, asc, am, sets, sk, cap) : R.Dr} &
  Learn.LiveCell(U32.is_ne(R.ik.id(ik), R.seed.id()), b, U32.to_nat(R.ik.n(ik)),
    Learn.target(Cert.step(a, id, x, prog, fuel), wb, x), R.ik.id(ik)) &
  State.Ready(Cert.Learned{log, a, tab, n, id, x, R.ik.id(ik)}, b, Cert.after(a, tab, id, x, R.ik.id(ik), prog, fuel), d,
    R.ik.n(ik), cap, R.ik.keys(ik), prog, fuel, wb)

def refine.at(+f: Nat, +log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +s: String, +i: U32, +id: U32, +x: U32, +p: U32, +keys: R.Trie<List<&2, R.Ix>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +ik: R.Ik,
    -got: R.Dl, evidence: State.After(log, a, tab, d, n, cap, id, x, prog, fuel, wb, ik, got)) ->
    Next(f, log, a, tab, d, n, cap, s, i, id, x, p, prog, fuel, wb, lead, asc, am, sets, sk, ik,
      follow(f, got, s, keys, n, i, id, x, p, prog, fuel, wb, lead, asc, am, sets, sk, cap)):
  (+b, (eq, (cell, ready))) = evidence
  +hit = R.dt.hit(Cert.step(a, id, x, prog, fuel))
  +dst = R.ik.id(ik)
  -next = Round.take.next(f, hit, U32.is_ne(dst, R.seed.id()), dst, s, T.reify(U32, Cert.after(a, tab, id, x, dst, prog, fuel)),
    T.reify(R.Sk, b), R.ik.keys(ik), R.ik.n(ik), i, x, p, prog, fuel, wb, lead, asc, am, sets, sk, cap)
  (b, ((%eq : {follow(f, _, s, keys, n, i, id, x, p, prog, fuel, wb, lead, asc, am, sets, sk, cap) == next : R.Dr}; {==}), (cell, ready)))

def refine(+f: Nat, +log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +s: String, +i: U32, +id: U32, +x: U32, +p: U32, +keys: R.Trie<List<&2, R.Ix>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +e: U32,
    dep: N.lt(d, 32n), tdep: N.lt(Nat.add(d, 7n), 32n), cap.fit: N.le(U32.to_nat(cap), L.pow2(d)),
    live: N.lt(U32.to_nat(id), U32.to_nat(n)), before: State.Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb)) ->
    Next(f, log, a, tab, d, n, cap, s, i, id, x, p, prog, fuel, wb, lead, asc, am, sets, sk,
      R.dfa.ik(R.dt.hit(Cert.step(a, id, x, prog, fuel)), keys, n, cap, Learn.target(Cert.step(a, id, x, prog, fuel), wb, x)),
      R.dfas(2n+f, R.DsLearn{}, R.Dz0{}, s, (T.reify(U32, tab), e), T.reify(R.Sk, a), keys, n, i, id, x, p,
        prog, fuel, wb, lead, asc, am, sets, sk, cap)):
  +dt = Cert.step(a, id, x, prog, fuel)
  +ik = R.dfa.ik(R.dt.hit(dt), keys, n, cap, Learn.target(dt, wb, x))
  -got = R.dfa.learn(Array.get(R.Sk, T.reify(R.Sk, a), id), T.reify(U32, tab), keys, n, id, x, prog, fuel, wb, cap)
  refine.at(f, log, a, tab, d, n, cap, s, i, id, x, p, keys, prog, fuel, wb, lead, asc, am, sets, sk, ik, got,
    State.learn(log, a, tab, d, n, cap, keys, id, x, prog, fuel, wb, dep, tdep, cap.fit, live, before))
