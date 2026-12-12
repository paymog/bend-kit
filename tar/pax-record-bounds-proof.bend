import Base
import ./archive-bounds-proof.bend as B
import ./pax-decimal-proof.bend as Dec
import ./tar.bend as Tar
import ../bytes/roundtrip-proof.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def digits_bound(+v: U32) -> N.le(U32.to_nat(Tar.digits(v)), 11n):
  %Equal.sym(U32, Tar.digits(v), Bytes.width(v), Dec.digits.width(v)) : N.le(U32.to_nat(_), 11n)
  Bytes.width_bound(v)

def digits_positive(+v: U32) -> N.le(1n, U32.to_nat(Tar.digits(v))):
  %Equal.sym(U32, Tar.digits(v), Bytes.width(v), Dec.digits.width(v)) : N.le(1n, U32.to_nat(_))
  Bytes.width_positive(v)

def length_nat(+nl: U32, +v: U32, +limit: U32, eq: {v == U32.add(U32.add(nl, 7), Tar.digits(v)) : U32},
    +room: N.le(Nat.add(U32.to_nat(nl), 18n), U32.to_nat(limit))) ->
    {U32.to_nat(v) == Nat.add(Nat.add(U32.to_nat(nl), 7n), U32.to_nat(Tar.digits(v))) : Nat}:
  +n = U32.to_nat(nl)
  +b = U32.add(nl, 7)
  +d = Tar.digits(v)
  +dn = U32.to_nat(d)
  +max = U32.to_nat(limit)
  +base_room : N.le(Nat.add(n, 7n), max) =
    N.le_trans(Nat.add(n, 7n), Nat.add(n, 18n), max, N.add_le_add_left(7n, 18n, n, {==}), room)
  +base_eq : {U32.to_nat(b) == Nat.add(n, 7n) : Nat} = B.exact(nl, 7, limit, base_room)
  +fits : N.le(Nat.add(U32.to_nat(b), dn), max) =
    (%Equal.sym(Nat, U32.to_nat(b), Nat.add(n, 7n), base_eq) : N.le(Nat.add(_, dn), max);
     %Equal.sym(Nat, Nat.add(Nat.add(n, 7n), dn), Nat.add(n, Nat.add(7n, dn)), N.add_assoc(n, 7n, dn)) : N.le(_, max);
     N.le_trans(Nat.add(n, Nat.add(7n, dn)), Nat.add(n, 18n), max,
       N.add_le_add_left(Nat.add(7n, dn), 18n, n, N.add_le_add_left(dn, 11n, 7n, digits_bound(v))), room))
  %Equal.sym(U32, v, U32.add(b, d), eq) : {U32.to_nat(_) == Nat.add(Nat.add(n, 7n), dn) : Nat}
  %base_eq : {U32.to_nat(U32.add(b, d)) == Nat.add(_, dn) : Nat}
  B.exact(b, d, limit, fits)
