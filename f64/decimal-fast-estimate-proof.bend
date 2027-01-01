import Base
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-estimate-room-proof.bend as Room
import ./decimal-estimate-bounds-proof.bend as Bounds
import ./decimal-estimate-slope-proof.bend as Slope
import ./decimal-fast-slope-proof.bend as Tight
import ./decimal-estimate-margin-proof.bend as Margin
import ./decimal-cache-product-interval-proof.bend as Cell
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def delta_lo(+x: Nat,fit: N.le(x,2099n)) -> N.le(Nat.mul(Nat.add(x,24n),U32.to_nat(671)),Nat.mul(12n,L.pow2(18n))):
  Bounds.power_gap(Nat.add(x,24n),U32.to_nat(671),3n,1n,10n,10n,20n,2n,18n,12n,Bounds.z_fit(x,fit),
    (%Bounds.pow_one(10n) : N.le(U32.to_nat(671),_); Slope.weak_low(671,1023,10n,10,{==},{==},{==})),{==},{==},{==})

def delta_hi(+x: Nat,fit: N.le(x,2099n)) -> N.le(Nat.mul(Nat.add(x,24n),U32.to_nat(1575)),Nat.mul(24n,L.pow2(18n))):
  Bounds.power_gap(Nat.add(x,24n),U32.to_nat(1575),3n,1n,10n,11n,21n,3n,18n,24n,Bounds.z_fit(x,fit),
    (%Bounds.pow_one(11n) : N.le(U32.to_nat(1575),_); Slope.weak_low(1575,2047,11n,11,{==},{==},{==})),{==},{==},{==})

def low_at(+x: U32,fit: N.le(U32.to_nat(x),2099n),proof: Word.Estimate<78913,x,L.pow2(18n)>) ->
    Margin.Between<Nat.add(U32.to_nat(Word.quotient(78913,x)),2n),Nat.add(U32.to_nat(x),24n),289n,87n,277n,578n>:
  Word.Estimate{division,range,_} = proof
  +u = L.pow2(18n)
  +r = Word.remainder(78913,x)
  +v = U32.to_nat(x)
  +q = U32.to_nat(Word.quotient(78913,x))
  Margin.below(q,r,u,Nat.add(v,24n),U32.to_nat(78913),Nat.add(q,2n),
    289n,87n,2n,U32.to_nat(671),277n,578n,12n,578n,division,{==},Tight.negative(),Field.pow2_pos(18n),
    N.le_of_lt(r,u,range),delta_lo(v,fit),{==},{==},{==})

def high_at(+x: U32,fit: N.le(U32.to_nat(x),2099n),proof: Word.Estimate<78913,x,L.pow2(18n)>) ->
    Margin.Between<Nat.add(U32.to_nat(Word.quotient(78913,x)),1n),Nat.add(U32.to_nat(x),24n),103n,31n,0n,127n>:
  Word.Estimate{division,range,_} = proof
  +u = L.pow2(18n)
  +r = Word.remainder(78913,x)
  +v = U32.to_nat(x)
  +q = U32.to_nat(Word.quotient(78913,x))
  Margin.above(q,r,u,Nat.add(v,24n),U32.to_nat(78913),Nat.add(q,1n),
    103n,31n,1n,U32.to_nat(1575),0n,127n,24n,127n,division,{==},Tight.positive(),Field.pow2_pos(18n),
    N.le_of_lt(r,u,range),delta_hi(v,fit),{==},{==},{==})

def bounds(+x: U32,+fit: N.le(U32.to_nat(x),2099n)) ->
    Margin.Between<Nat.add(U32.to_nat(Word.quotient(78913,x)),2n),Nat.add(U32.to_nat(x),24n),289n,87n,277n,578n> &
    Margin.Between<Nat.add(U32.to_nat(Word.quotient(78913,x)),1n),Nat.add(U32.to_nat(x),24n),103n,31n,0n,127n>:
  +est = Room.shipped(x,fit)
  (low_at(x,fit,est),high_at(x,fit,est))
