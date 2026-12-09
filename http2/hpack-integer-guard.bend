import Base
import ../bits/field-proof.bend as Bits
import ../bytes/copy-model.bend as Copy
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def remaining.le(+acc: Nat, +d: Nat, +top: Nat, h: MNat.le(Nat.add(acc, d), top)) -> MNat.le(acc, top):
  MNat.le_trans(acc, Nat.add(acc, d), top, MNat.le_add_right(acc, d), h)

def remaining.div(+scale: Nat, +digit: Nat, +acc: Nat, +top: Nat, pos: MNat.lt(0n, scale),
    bound: MNat.le(Nat.add(acc, Nat.mul(digit, scale)), top)) -> MNat.le(digit, Nat.div(Nat.sub(top, acc), scale)):
  match scale:
    case 0n:
      Empty.absurd(MNat.le(digit, Nat.div(Nat.sub(top, acc), 0n)), MNat.lt_zero(0n)(pos))
    case 1n+ +p:
      %Equal.sym(Bool, Nat.is_le(digit, Nat.div(Nat.sub(top, acc), 1n+p)), Nat.is_le(Nat.mul(digit, 1n+p), Nat.sub(top, acc)), MNat.le_div_iff_mul_le(digit, Nat.sub(top, acc), p)) :
        {_ == True{} : Bool}
      Copy.le_sub_of_add_le(acc, Nat.mul(digit, 1n+p), top, bound)

def at(+digit: U32, +acc: U32, +top: U32, +shift: Nat,
    +bound: MNat.le(Nat.add(U32.to_nat(acc), Nat.mul(U32.to_nat(digit), Lemmas.pow2(shift))), U32.to_nat(top))) ->
    {U32.is_le(digit, U32.shrn(U32.sub(top, acc), shift)) == True{} : Bool}:
  +a = U32.to_nat(acc)
  +d = U32.to_nat(digit)
  +m = U32.to_nat(top)
  +b = Lemmas.pow2(shift)
  %Lemmas.u32_cmp_nat_sym(digit, U32.shrn(U32.sub(top, acc), shift)) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.shrn(U32.sub(top, acc), shift)), Nat.div(U32.to_nat(U32.sub(top, acc)), b), Bits.shrn_nat(U32.sub(top, acc), shift)) :
    MNat.le(d, _)
  %Equal.sym(Nat, U32.to_nat(U32.sub(top, acc)), Nat.sub(m, a), Lemmas.u32_sub_nat(top, acc, remaining.le(a, Nat.mul(d, b), m, bound))) :
    MNat.le(d, Nat.div(_, b))
  remaining.div(b, d, a, m, Bits.pow2_pos(shift), bound)

def update.text(+acc: U32, +word: U32, +prod: Nat, +lim: Nat,
    +eq: {U32.to_nat(word) == prod : Nat},
    bound: MNat.lt(Nat.add(U32.to_nat(acc), prod), lim), fits: MNat.le(lim, Lemmas.pow2(32n))) ->
    {U32.to_nat(U32.add(acc, word)) == Nat.add(U32.to_nat(acc), prod) : Nat}:
  +s = U32.to_nat(acc)
  +part = U32.to_nat(word)
  +h : MNat.lt(Nat.add(s, part), Lemmas.pow2(32n)) =
    (%Equal.sym(Nat, part, prod, eq) : MNat.lt(Nat.add(s, _), Lemmas.pow2(32n)); MNat.lt_of_lt_of_le(Nat.add(s, prod), lim, Lemmas.pow2(32n), bound, fits))
  %eq : {U32.to_nat(U32.add(acc, word)) == Nat.add(s, _) : Nat}
  Lemmas.u32_add_nat(acc, word, h)

def update(+digit: U32, +acc: U32, +shift: Nat, +lim: Nat,
    +bound: MNat.lt(Nat.add(U32.to_nat(acc), Nat.mul(U32.to_nat(digit), Lemmas.pow2(shift))), lim),
    +fits: MNat.le(lim, Lemmas.pow2(32n))) ->
    {U32.to_nat(U32.add(acc, U32.shln(digit, shift))) == Nat.add(U32.to_nat(acc), Nat.mul(U32.to_nat(digit), Lemmas.pow2(shift))) : Nat}:
  +p = Nat.mul(U32.to_nat(digit), Lemmas.pow2(shift))
  +s = U32.to_nat(acc)
  +room : MNat.lt(p, Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(p, Nat.add(s, p), Lemmas.pow2(32n), MNat.le_add_left(p, s),
    MNat.lt_of_lt_of_le(Nat.add(s, p), lim, Lemmas.pow2(32n), bound, fits))
  update.text(acc, U32.shln(digit, shift), p, lim, Bits.shln_nat(digit, shift, room), bound, fits)
