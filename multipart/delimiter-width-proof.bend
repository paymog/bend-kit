import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./decode-start-proof.bend as Count
import ./wire-frame-proof.bend as Wire

def lower(+b: String) -> N.le(4n, String.length(Wire.delimiter(b))):
  N.le_add_right(4n, String.length(b))

def fits_four(+b: String, +bound: Nat, nf: N.lt(String.length(Wire.delimiter(b)), bound)) -> N.lt(4n, bound):
  N.lt_of_le_of_lt(4n, String.length(Wire.delimiter(b)), bound, lower(b), nf)

def credit(+b: String, +w: U32, h: {U32.to_nat(w) == String.length(Wire.delimiter(b)) : Nat}) -> N.lt(2n, U32.to_nat(w)):
  %Equal.sym(Nat, U32.to_nat(w), String.length(Wire.delimiter(b)), h) : N.lt(2n, _)
  N.lt_of_lt_of_le(2n, 4n, String.length(Wire.delimiter(b)), {==}, lower(b))

def word(+b: String, +bound: Nat, wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(Wire.delimiter(b)), bound)) ->
    {U32.to_nat(B.count(Wire.delimiter(b), 0)) == String.length(Wire.delimiter(b)) : Nat}:
  Count.count(Wire.delimiter(b), bound, wide, nf)

def sub(+w: U32, +h: N.le(1n, U32.to_nat(w))) ->
    {U32.to_nat(w) == 1n+U32.to_nat(U32.sub(w, 1)) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(w, 1)), Nat.sub(U32.to_nat(w), 1n), L.u32_sub_nat(w, 1, h)) : {U32.to_nat(w) == 1n+_ : Nat}
  Equal.sym(Nat, Nat.add(1n, Nat.sub(U32.to_nat(w), 1n)), U32.to_nat(w), N.add_sub_of_le(1n, U32.to_nat(w), h))

def small_prefix(+b: String, +w: U32, +h: {U32.to_nat(w) == String.length(Wire.delimiter(b)) : Nat}) -> N.le(2n, U32.to_nat(U32.sub(w, 1))):
  +l : N.le(1n, U32.to_nat(w)) = (%Equal.sym(Nat, U32.to_nat(w), String.length(Wire.delimiter(b)), h) : N.le(1n, _); N.le_add_right(1n, 3n+String.length(b)))
  %Equal.sym(Nat, U32.to_nat(U32.sub(w, 1)), Nat.sub(U32.to_nat(w), 1n), L.u32_sub_nat(w, 1, l)) : N.le(2n, _)
  %Equal.sym(Nat, U32.to_nat(w), String.length(Wire.delimiter(b)), h) : N.le(2n, Nat.sub(_, 1n))
  N.le_add_right(2n, 1n+String.length(b))
