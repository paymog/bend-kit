import Base
import ./hpack-integer-proof.bend as Integer
import ../bytes/decimal-proof.bend as Decimal
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def before(+acc: U32, +rem: U32, +scale: Nat) -> Nat:
  Nat.add(U32.to_nat(acc), Nat.mul(U32.to_nat(rem), scale))

def partial(+acc: U32, +rem: U32, +scale: Nat) -> Nat:
  Nat.add(U32.to_nat(acc), Nat.mul(U32.to_nat(U32.and(rem, 127)), scale))

def tail(+rem: U32, +scale: Nat) -> Nat:
  Nat.mul(U32.to_nat(U32.shrn(rem, 7n)), Nat.mul(128n, scale))

def carry(+acc: U32, +rem: U32, +scale: Nat) -> {before(acc, rem, scale) == Nat.add(partial(acc, rem, scale), tail(rem, scale)) : Nat}:
  %Integer.split(rem) : {Nat.add(U32.to_nat(acc), Nat.mul(_, scale)) == Nat.add(partial(acc, rem, scale), tail(rem, scale)) : Nat}
  Integer.carry(U32.to_nat(acc), scale, 128n, U32.to_nat(U32.and(rem, 127)), U32.to_nat(U32.shrn(rem, 7n)))

def digit.le(+acc: U32, +rem: U32, +scale: Nat, +target: U32,
    eq: {before(acc, rem, scale) == U32.to_nat(target) : Nat},
    split: {before(acc, rem, scale) == Nat.add(partial(acc, rem, scale), tail(rem, scale)) : Nat}) ->
    MNat.le(partial(acc, rem, scale), U32.to_nat(target)):
  %eq : MNat.le(partial(acc, rem, scale), _)
  %Equal.sym(Nat, before(acc, rem, scale), Nat.add(partial(acc, rem, scale), tail(rem, scale)), split) : MNat.le(partial(acc, rem, scale), _)
  MNat.le_add_right(partial(acc, rem, scale), tail(rem, scale))
def upper(+target: U32, +top: U32, max_eq: {top == 4294967295 : U32}) -> MNat.le(U32.to_nat(target), U32.to_nat(top)):
  %Equal.sym(Cmp, Nat.cmp(U32.to_nat(target), U32.to_nat(top)), U32.cmp(target, top), Lemmas.u32_cmp_nat_sym(target, top)) :
    {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(U32, top, 4294967295, max_eq) : {U32.is_le(target, _) == True{} : Bool}
  Decimal.u32_le_max(target)

def fit(+acc: U32, +rem: U32, +scale: Nat, +target: U32, +top: U32, max_eq: {top == 4294967295 : U32},
    eq: {before(acc, rem, scale) == U32.to_nat(target) : Nat}) -> MNat.le(partial(acc, rem, scale), U32.to_nat(top)):
  MNat.le_trans(partial(acc, rem, scale), U32.to_nat(target), U32.to_nat(top),
    digit.le(acc, rem, scale, target, eq, carry(acc, rem, scale)), upper(target, top, max_eq))
