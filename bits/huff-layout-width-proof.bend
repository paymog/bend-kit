import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./field-proof.bend as F
import ./capacity-proof.bend as C
import ./huff-reserve-proof.bend as R

def width(+root: U32, +max: U32, +gap: Nat, h: {U32.to_nat(U32.sub(max, root)) == gap : Nat}, fit: N.lt(gap, 32n)) ->
    {U32.to_nat(R.size(root, max)) == L.pow2(gap) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(max, root)), gap, h) : {U32.to_nat(U32.shln(1, _)) == L.pow2(gap) : Nat}
  F.shln_one_nat(gap, fit)

def delta(+max: U32, +hi: N.le(U32.to_nat(max), 16n), lo: N.le(9n, U32.to_nat(max))) -> N.le(U32.to_nat(U32.sub(max, 9)), 7n):
  %Equal.sym(Nat, U32.to_nat(U32.sub(max, 9)), Nat.sub(U32.to_nat(max), 9n), L.u32_sub_nat(max, 9, lo)) : N.le(_, 7n)
  N.sub_le_sub_right(U32.to_nat(max), 16n, hi, 9n)

def capacity(+root: U32, +max: U32, +d: Nat, +gap: Nat, +budget: Nat,
    h: {U32.to_nat(U32.sub(max, root)) == gap : Nat}, word: N.lt(gap, 32n), eq: {Nat.add(d, gap) == budget : Nat}) ->
    {Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))) == L.pow2(budget) : Nat}:
  %Equal.sym(Nat, U32.to_nat(R.size(root, max)), L.pow2(gap), width(root, max, gap, h, word)) :
    {Nat.mul(L.pow2(d), _) == L.pow2(budget) : Nat}
  %eq : {Nat.mul(L.pow2(d), L.pow2(gap)) == L.pow2(_) : Nat}
  Equal.sym(Nat, L.pow2(Nat.add(d, gap)), Nat.mul(L.pow2(d), L.pow2(gap)), F.pow2_add(d, gap))

def large(+max: U32, +lo: N.le(9n, U32.to_nat(max)), +hi: N.le(U32.to_nat(max), 16n)) ->
    N.le(Nat.mul(L.pow2(9n), U32.to_nat(R.size(9, max))), L.pow2(16n)):
  +gap = U32.to_nat(U32.sub(max, 9))
  +n = Nat.add(9n, gap)
  +h = delta(max, hi, lo)
  +d = N.lt_of_le_of_lt(gap, 7n, 32n, h, {==})
  %Equal.sym(Nat, Nat.mul(L.pow2(9n), U32.to_nat(R.size(9, max))), L.pow2(n), capacity(9, max, 9n, gap, n, {==}, d, {==})) :
    N.le(_, L.pow2(16n))
  C.pow_le(n, 16n, N.add_le_add_left(gap, 7n, 9n, h))
