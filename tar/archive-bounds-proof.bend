import Base
import ./pax-decimal-proof.bend as Dec
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def segment(+p: U32, +n: U32, +hi: U32, +h: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(hi))) -> {Bytes.fits(hi, p, n) == True{} : Bool}:
  +a = U32.to_nat(p)
  +b = U32.to_nat(n)
  +c = U32.to_nat(hi)
  +nb : N.le(b, c) = N.le_trans(b, Nat.add(a, b), c, N.le_add_left(b, a), h)
  +diff = U32.sub(hi, n)
  +room : N.le(a, U32.to_nat(diff)) =
    (%Equal.sym(Nat, U32.to_nat(diff), Nat.sub(c, b), L.u32_sub_nat(hi, n, nb)) : N.le(a, _);
     %N.add_sub_cancel(a, b) : N.le(_, Nat.sub(c, b));
     N.sub_le_sub_right(Nat.add(a, b), c, h, b))
  %Equal.sym(Bool, U32.is_le(n, hi), True{}, Dec.le.word(n, hi, nb)) : {Bool.and(_, U32.is_le(p, diff)) == True{} : Bool}
  Dec.le.word(p, diff, room)

def cursor(+len: U32, +p: U32, +lo: U32, +hi: U32, +n: U32,
    start: N.le(U32.to_nat(lo), U32.to_nat(p)), end: N.le(U32.to_nat(hi), U32.to_nat(len)), room: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(hi))) ->
    {Bytes.Cursor.fits(len, p, lo, hi, n) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(lo, p), True{}, Dec.le.word(lo, p, start)) : {Bool.and(Bool.and(_, U32.is_le(hi, len)), Bytes.fits(hi, p, n)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_le(hi, len), True{}, Dec.le.word(hi, len, end)) : {Bool.and(_, Bytes.fits(hi, p, n)) == True{} : Bool}
  segment(p, n, hi, room)

def exact(+p: U32, +n: U32, +hi: U32, room: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(hi))) ->
    {U32.to_nat(U32.add(p, n)) == Nat.add(U32.to_nat(p), U32.to_nat(n)) : Nat}:
  L.u32_add_nat(p, n, N.lt_of_le_of_lt(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(hi), L.pow2(32n), room, L.u32_to_nat_lt(hi)))

def after(+p: U32, +n: U32, +hi: U32, +room: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(hi))) -> N.le(U32.to_nat(U32.add(p, n)), U32.to_nat(hi)):
  %Equal.sym(Nat, U32.to_nat(U32.add(p, n)), Nat.add(U32.to_nat(p), U32.to_nat(n)), exact(p, n, hi, room)) : N.le(_, U32.to_nat(hi))
  room
