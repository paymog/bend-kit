import Base
import ./hpack-integer-fuel.bend as Fuel
import ./hpack-integer-tail-round.bend as Tail
import ./hpack-integer-measure.bend as Measure
import ../bits/field-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def bits(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 7n+bits(p)

def capacity(+n: Nat) -> {Fuel.capacity(n) == Lemmas.pow2(bits(n)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      %Equal.sym(Nat, Fuel.capacity(p), Lemmas.pow2(bits(p)), capacity(p)) :
        {Nat.mul(_, 128n) == Lemmas.pow2(bits(1n+p)) : Nat}
      %Equal.sym(Nat, Lemmas.pow2(bits(1n+p)), Nat.mul(128n, Lemmas.pow2(bits(p))), Bits.pow2_add(7n, bits(p))) :
        {Nat.mul(Lemmas.pow2(bits(p)), 128n) == _ : Nat}
      MNat.mul_comm(Lemmas.pow2(bits(p)), 128n)

def room.with_cap(+n: Nat, +w: U32, +cap: Nat, bound: MNat.lt(U32.to_nat(w), cap), eq: {Fuel.capacity(1n+n) == cap : Nat}) ->
    Fuel.Room(1n+n, w, True{}):
  %Equal.sym(Nat, Fuel.capacity(1n+n), cap, eq) : MNat.lt(U32.to_nat(w), _)
  bound

def room(+n: Nat, +w: U32, +lim: Nat, upper: MNat.lt(U32.to_nat(w), lim), width: MNat.le(lim, Lemmas.pow2(bits(1n+n)))) ->
    Fuel.Room(1n+n, w, True{}):
  room.with_cap(n, w, Lemmas.pow2(bits(1n+n)), MNat.lt_of_lt_of_le(U32.to_nat(w), lim, Lemmas.pow2(bits(1n+n)), upper, width), capacity(1n+n))

def shifts() -> Tail.Shifts(5n, 0):
  ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))

def start(+value: U32, +mask: U32, +ge: MNat.le(U32.to_nat(mask), U32.to_nat(value))) ->
    {Measure.before(mask, U32.sub(value, mask), 1n) == U32.to_nat(value) : Nat}:
  %Equal.sym(Nat, Nat.mul(U32.to_nat(U32.sub(value, mask)), 1n), U32.to_nat(U32.sub(value, mask)), MNat.mul_one(U32.to_nat(U32.sub(value, mask)))) :
    {Nat.add(U32.to_nat(mask), _) == U32.to_nat(value) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.sub(value, mask)), Nat.sub(U32.to_nat(value), U32.to_nat(mask)), Lemmas.u32_sub_nat(value, mask, ge)) :
    {Nat.add(U32.to_nat(mask), _) == U32.to_nat(value) : Nat}
  MNat.add_sub_of_le(U32.to_nat(mask), U32.to_nat(value), ge)
