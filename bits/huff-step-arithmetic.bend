import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./field-proof.bend as Field
import ./huff-count-nat-proof.bend as C
import ./huff-kraft.bend as K

def shift(+w: U32, +k: Nat, +limit: Nat, width: {L.pow2(32n) == limit : Nat}, h: N.lt(Nat.mul(U32.to_nat(w), L.pow2(k)), limit)) ->
    {U32.to_nat(U32.shln(w, k)) == Nat.mul(U32.to_nat(w), L.pow2(k)) : Nat}:
  Field.shln_nat(w, k, C.below(Nat.mul(U32.to_nat(w), L.pow2(k)), limit, width, h))

def double_mul(+n: Nat) -> {Nat.mul(n, 2n) == Nat.double(n) : Nat}:
  Equal.trans(Nat, Nat.mul(n, 2n), Nat.double(Nat.mul(n, 1n)), Nat.double(n),
    Equal.sym(Nat, Nat.double(Nat.mul(n, 1n)), Nat.mul(n, 2n), N.mul_double_sym(n, 1n)),
    Equal.cong(Nat, Nat, Nat.double, Nat.mul(n, 1n), n, N.mul_one(n)))

def twice(+w: U32, +limit: Nat, width: {L.pow2(32n) == limit : Nat}, h: N.lt(Nat.double(U32.to_nat(w)), limit)) ->
    {U32.to_nat(U32.shln(w, 1n)) == Nat.double(U32.to_nat(w)) : Nat}:
  +n = U32.to_nat(w)
  +e = double_mul(n)
  room : N.lt(Nat.mul(n, 2n), limit) = (%Equal.sym(Nat, Nat.mul(n, 2n), Nat.double(n), e) : N.lt(_, limit); h)
  %e : {U32.to_nat(U32.shln(w, 1n)) == _ : Nat}
  shift(w, 1n, limit, width, room)

def conserve(+first: Nat, +count: Nat, +left: Nat, h: N.le(count, left)) ->
    {Nat.add(Nat.double(Nat.add(first, count)), Nat.double(Nat.sub(left, count))) == Nat.double(Nat.add(first, left)) : Nat}:
  +rest = Nat.sub(left, count)
  %Equal.sym(Nat, Nat.add(Nat.double(Nat.add(first, count)), Nat.double(rest)), Nat.double(Nat.add(Nat.add(first, count), rest)), N.double_add_sym(Nat.add(first, count), rest)) :
    {_ == Nat.double(Nat.add(first, left)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(first, count), rest), Nat.add(first, Nat.add(count, rest)), N.add_assoc(first, count, rest)) :
    {Nat.double(_) == Nat.double(Nat.add(first, left)) : Nat}
  Equal.cong(Nat, Nat, x => Nat.double(Nat.add(first, x)), Nat.add(count, rest), left, N.add_sub_of_le(count, left, h))

def room_sum(+first: Nat, +count: Nat, +left: Nat, +limit: Nat, h: N.le(count, left), fit: N.lt(Nat.double(Nat.add(first, left)), limit)) ->
    N.lt(Nat.double(Nat.add(first, count)), limit):
  N.lt_of_le_of_lt(Nat.double(Nat.add(first, count)), Nat.double(Nat.add(first, left)), limit,
    N.double_le_double(Nat.add(first, count), Nat.add(first, left), N.add_le_add_left(count, left, first, h)), fit)

def shift_sum(+code: U32, +count: U32, +limit: Nat, +width: {L.pow2(32n) == limit : Nat},
    +fit: N.lt(Nat.double(Nat.add(U32.to_nat(code), U32.to_nat(count))), limit)) ->
    {U32.to_nat(U32.shln(U32.add(code, count), 1n)) == Nat.double(Nat.add(U32.to_nat(code), U32.to_nat(count))) : Nat}:
  +mid = Nat.add(U32.to_nat(code), U32.to_nat(count))
  +w = U32.add(code, count)
  +e = C.add(code, count, limit, width, N.lt_of_le_of_lt(mid, Nat.double(mid), limit, K.scale_ge(1n, mid), fit))
  %e : {U32.to_nat(U32.shln(w, 1n)) == Nat.double(_) : Nat}
  twice(w, limit, width, (%Equal.sym(Nat, U32.to_nat(w), mid, e) : N.lt(Nat.double(_), limit); fit))
