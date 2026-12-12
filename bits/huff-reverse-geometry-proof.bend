import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-reverse-proof.bend as R
import ./huff-bit-list-proof.bend as Bits

def clean(+len: U32, +v: U32, fits: N.le(U32.to_nat(len), 32n), inside: N.lt(U32.to_nat(v), L.pow2(U32.to_nat(len)))) ->
    {R.eval(R.bits(U32.to_nat(len), v)) == v : U32}:
  Equal.trans(U32, R.eval(R.bits(U32.to_nat(len), v)), U32.and(v, B.mask(len)), v, Bits.mask(len, v), F.and_mask_small(v, len, fits, inside))

def to_bits(+len: Nat, +v: U32) -> {B.rev(len, v, 0) == R.eval(R.reverse(R.bits(len, v), Nil{})) : U32}:
  R.represent(len, v, Nil{})

def from_list(+xs: List<&2, Bool>, +n: Nat, +width: {List.length(&2, Bool, xs) == n : Nat}, fit: N.le(n, 32n)) ->
    {R.bits(n, R.eval(xs)) == xs : List<&2, Bool>}:
  %width : {R.bits(_, R.eval(xs)) == xs : List<&2, Bool>}
  Bits.inverse(xs, (%Equal.sym(Nat, List.length(&2, Bool, xs), n, width) : N.le(_, 32n); fit))

def reversed_bits(+n: Nat, +v: U32, fit: N.le(n, 32n)) -> {R.bits(n, B.rev(n, v, 0)) == R.reverse(R.bits(n, v), Nil{}) : List<&2, Bool>}:
  +xs = R.bits(n, v)
  +rev = R.reverse(xs, Nil{})
  +size = Equal.trans(Nat, List.length(&2, Bool, rev), List.length(&2, Bool, xs), n, R.reversed_width(xs), R.width(n, v))
  %Equal.sym(U32, B.rev(n, v, 0), R.eval(rev), to_bits(n, v)) : {R.bits(n, _) == rev : List<&2, Bool>}
  from_list(rev, n, size, fit)

def reversed_fits(+n: Nat, +v: U32, fit: N.le(n, 32n)) -> N.lt(U32.to_nat(B.rev(n, v, 0)), L.pow2(n)):
  +xs = R.bits(n, v)
  +rev = R.reverse(xs, Nil{})
  +count = List.length(&2, Bool, rev)
  +size = Equal.trans(Nat, count, List.length(&2, Bool, xs), n, R.reversed_width(xs), R.width(n, v))
  +len_fit : N.le(count, 32n) = (%Equal.sym(Nat, count, n, size) : N.le(_, 32n); fit)
  %Equal.sym(U32, B.rev(n, v, 0), R.eval(rev), to_bits(n, v)) : N.lt(U32.to_nat(_), L.pow2(n))
  %Equal.sym(Nat, U32.to_nat(R.eval(rev)), Bits.value(rev), Bits.eval_nat(rev, len_fit)) : N.lt(_, L.pow2(n))
  %size : N.lt(Bits.value(rev), L.pow2(_))
  Bits.value_small(rev)

def involution(+len: U32, +v: U32, +fits: N.le(U32.to_nat(len), 32n), inside: N.lt(U32.to_nat(v), L.pow2(U32.to_nat(len)))) ->
    {B.rev(U32.to_nat(len), B.rev(U32.to_nat(len), v, 0), 0) == v : U32}:
  +n = U32.to_nat(len)
  +a = B.rev(n, v, 0)
  +xs = R.bits(n, v)
  +rev = R.reverse(xs, Nil{})
  %Equal.sym(U32, B.rev(n, a, 0), R.eval(R.reverse(R.bits(n, a), Nil{})), to_bits(n, a)) : {_ == v : U32}
  %Equal.sym(List<&2, Bool>, R.bits(n, a), rev, reversed_bits(n, v, fits)) : {R.eval(R.reverse(_, Nil{})) == v : U32}
  %Equal.sym(List<&2, Bool>, R.reverse(rev, Nil{}), xs, R.flip(xs, Nil{})) : {R.eval(_) == v : U32}
  clean(len, v, fits, inside)
