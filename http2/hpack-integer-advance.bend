import Base
import ./hpack-integer-guard.bend as Guard
import ./hpack-integer-measure.bend as Measure
import ../bits/field-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def scale(+shift: U32, exact: {U32.to_nat(U32.add(shift, 7)) == Nat.add(7n, U32.to_nat(shift)) : Nat}) ->
    {Lemmas.pow2(U32.to_nat(U32.add(shift, 7))) == Nat.mul(128n, Lemmas.pow2(U32.to_nat(shift))) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.add(shift, 7)), Nat.add(7n, U32.to_nat(shift)), exact) :
    {Lemmas.pow2(_) == Nat.mul(128n, Lemmas.pow2(U32.to_nat(shift))) : Nat}
  Bits.pow2_add(7n, U32.to_nat(shift))

def count(+acc: U32, +rem: U32, +shift: U32) -> U32:
  U32.add(acc, U32.shln(U32.and(rem, 127), U32.to_nat(shift)))

def measure(+acc: U32, +rem: U32, +shift: U32, +target: U32,
    +eq: {Measure.before(acc, rem, Lemmas.pow2(U32.to_nat(shift))) == U32.to_nat(target) : Nat},
    exact: {U32.to_nat(U32.add(shift, 7)) == Nat.add(7n, U32.to_nat(shift)) : Nat},
    update: {U32.to_nat(count(acc, rem, shift)) == Measure.partial(acc, rem, Lemmas.pow2(U32.to_nat(shift))) : Nat}) ->
    {Measure.before(count(acc, rem, shift), U32.shrn(rem, 7n), Lemmas.pow2(U32.to_nat(U32.add(shift, 7)))) == U32.to_nat(target) : Nat}:
  +s = Lemmas.pow2(U32.to_nat(shift))
  %Equal.sym(Nat, U32.to_nat(count(acc, rem, shift)), Measure.partial(acc, rem, s), update) :
    {Nat.add(_, Nat.mul(U32.to_nat(U32.shrn(rem, 7n)), Lemmas.pow2(U32.to_nat(U32.add(shift, 7))))) == U32.to_nat(target) : Nat}
  %Equal.sym(Nat, Lemmas.pow2(U32.to_nat(U32.add(shift, 7))), Nat.mul(128n, s), scale(shift, exact)) :
    {Nat.add(Measure.partial(acc, rem, s), Nat.mul(U32.to_nat(U32.shrn(rem, 7n)), _)) == U32.to_nat(target) : Nat}
  %Measure.carry(acc, rem, s) : {_ == U32.to_nat(target) : Nat}
  eq

def fits(+acc: U32, +rem: U32, +shift: U32, +target: U32, +lim: Nat,
    eq: {Measure.before(acc, rem, Lemmas.pow2(U32.to_nat(shift))) == U32.to_nat(target) : Nat},
    upper: MNat.lt(U32.to_nat(target), lim), width: MNat.le(lim, Lemmas.pow2(32n))) ->
    {U32.to_nat(count(acc, rem, shift)) == Measure.partial(acc, rem, Lemmas.pow2(U32.to_nat(shift))) : Nat}:
  +s = Lemmas.pow2(U32.to_nat(shift))
  Guard.update(U32.and(rem, 127), acc, U32.to_nat(shift), lim,
    MNat.lt_of_le_of_lt(Measure.partial(acc, rem, s), U32.to_nat(target), lim,
      Measure.digit.le(acc, rem, s, target, eq, Measure.carry(acc, rem, s)), upper), width)

def step(+acc: U32, +rem: U32, +shift: U32, +target: U32, +lim: Nat,
    +eq: {Measure.before(acc, rem, Lemmas.pow2(U32.to_nat(shift))) == U32.to_nat(target) : Nat},
    exact: {U32.to_nat(U32.add(shift, 7)) == Nat.add(7n, U32.to_nat(shift)) : Nat},
    upper: MNat.lt(U32.to_nat(target), lim), width: MNat.le(lim, Lemmas.pow2(32n))) ->
    {Measure.before(count(acc, rem, shift), U32.shrn(rem, 7n), Lemmas.pow2(U32.to_nat(U32.add(shift, 7)))) == U32.to_nat(target) : Nat}:
  measure(acc, rem, shift, target, eq, exact, fits(acc, rem, shift, target, lim, eq, upper, width))

def finish(+acc: U32, +rem: U32, +shift: U32, +target: U32,
    rem_zero: {U32.to_nat(rem) == 0n : Nat},
    eq: {Measure.before(acc, rem, Lemmas.pow2(U32.to_nat(shift))) == U32.to_nat(target) : Nat}) -> {acc == target : U32}:
  +s = Lemmas.pow2(U32.to_nat(shift))
  +a = U32.to_nat(acc)
  +v = U32.to_nat(target)
  Lemmas.u32_to_nat_inj(acc, target,
    (%MNat.add_zero(a) : {_ == v : Nat}
     %MNat.zero_mul(s) : {Nat.add(a, _) == v : Nat}
     %rem_zero : {Nat.add(a, Nat.mul(_, s)) == v : Nat}
     eq))
