import Base
import ./regex.bend as R
import ./dfa-array-proof.bend as A
import ./dfa-idle-proof.bend as Idle
import ./dfa-init-proof.bend as Init
import ./dfa-table-certificate.bend as Cert
import ./dfa-loop-state-proof.bend as State
import ../encoding/utf8-arithmetic-proof.bend as U
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The arrays given to the first cached round satisfy the same invariants
# as the arrays returned by a learn round.
def Established(+d: Nat, +cap: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Type:
  {T.reify(R.Sk, Init.initial(d)) == R.dk.sts(d) : Array<R.Sk>} &
  {T.reify(U32, A.fill(U32, Nat.add(d, 7n), 0)) == Array.new(U32, Nat.add(d, 7n), 0) : Array<U32>} &
  State.Ready(Cert.EmptyTable{}, Init.initial(d), A.fill(U32, Nat.add(d, 7n), 0), d, 3, cap, R.dk.keys(cap), prog, fuel, wb)

def establish(+d: Nat, +cap: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +hd: N.lt(d, 32n), +h: N.lt(2n, L.pow2(d)), h0: {U32.is_lt(0, cap) == True{} : Bool},
    h1: {U32.is_lt(1, cap) == True{} : Bool}, +h2: {U32.is_lt(2, cap) == True{} : Bool}) ->
    Established(d, cap, prog, fuel, wb):
  +dt = Nat.add(d, 7n)
  +count = N.succ_le_of_lt(2n, U32.to_nat(cap), U.lt.nat(2, cap, h2))
  (Init.initial.array(d), (A.fill.bridge(U32, dt, 0),
    (Init.initial.shape(d), (A.fill.shape(U32, dt, 0), (Init.initial.index(d, cap, hd, h, h0, h1, h2),
      (N.le_refl(3n), (count, (Idle.initial(d, hd, h), {==}))))))))

def start(+len: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, facts: Init.Layout(R.dk.depth(len), R.dk.tab(len), R.dk.cap(len))) ->
    Established(R.dk.depth(len), R.dk.cap(len), prog, fuel, wb):
  (hd, (_, (_, (_, (fit, (h0, (h1, h2))))))) = facts
  establish(R.dk.depth(len), R.dk.cap(len), prog, fuel, wb, hd, fit, h0, h1, h2)
