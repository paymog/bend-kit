import Base
import ./f64.bend as F
import ./mul-unpack-proof.bend as Parts
import ./mul-operand-proof.bend as Operand
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-nearest-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ./decimal-estimate-room-proof.bend as Pow
import ./round-unit-add-proof.bend as U
import ./round-significand-proof.bend as Sig
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Normality<-e: Nat,-floor: Nat,-rank: Nat,-hidden: Nat> is Data:
  AtFloor{exponent: {e == floor : Nat}}
  Normal{leading: N.le(hidden,rank)}

def when_higher(+e: Nat,+other: Nat,+floor: Nat,+m: Nat,+hidden: Nat,condition: Normality<e,floor,m,hidden>,at_least: N.le(floor,other),greater: N.lt(other,e)) -> N.le(hidden,m):
  match condition:
    case Normal{leading}: leading
    case AtFloor{eq}:
      Empty.absurd(N.le(hidden,m),N.lt_irrefl(floor)(N.lt_of_le_of_lt(floor,other,floor,at_least,(%eq : N.lt(other,_); greater))))

def hidden_floor(+base: Nat,+limb: Nat,+hidden: Nat,+hi: Nat,+lo: Nat,
    power: {Nat.mul(limb,base) == hidden : Nat},lead: N.le(limb,hi)) -> N.le(hidden,Nat.add(Nat.mul(hi,base),lo)):
  +h = Nat.mul(limb,base)
  +t = Nat.mul(hi,base)
  %power : N.le(_,Nat.add(t,lo))
  N.le_trans(h,t,Nat.add(t,lo),N.mul_le_mul_right(limb,hi,base,lead),N.le_add_right(t,lo))

def normal_rank(+base: Nat,+h: U32,+l: U32,+hidden: Nat,eq: {Fields.high(h) == U.sig_word(h) : U32},
    power: {Nat.mul(L.pow2(20n),base) == hidden : Nat},span: N.le(L.pow2(20n),U32.to_nat(U.sig_word(h))) & N.lt(U32.to_nat(U.sig_word(h)),L.pow2(21n))) ->
    N.le(hidden,W.rank(base,Parts.mantissa(h,l))):
  (lead,fit) = span
  %Equal.sym(U32,Fields.high(h),U.sig_word(h),eq) : N.le(hidden,W.rank(base,F.W2{_,l}))
  hidden_floor(base,L.pow2(20n),hidden,U32.to_nat(U.sig_word(h)),U32.to_nat(l),power,lead)

def normality_at(tiny: Bool,+base: Nat,+h: U32,+l: U32,+hidden: Nat,
    power: {Nat.mul(L.pow2(20n),base) == hidden : Nat},biased: {Fields.biased(h) == Bool.pick(U32,tiny,1,Fields.exponent(h)) : U32},fields: Fields.FieldProof<h,tiny>) ->
    Normality<U32.to_nat(Parts.exponent(h)),U32.to_nat(4097),W.rank(base,Parts.mantissa(h,l)),hidden>:
  match tiny fields:
    case True{} Fields.FieldProof{fit,upper,eq}:
      AtFloor{(%Equal.sym(U32,Fields.biased(h),1,biased) : {U32.to_nat(U32.add(_,4096)) == U32.to_nat(4097) : Nat}; {==})}
    case False{} Fields.FieldProof{fit,upper,eq}:
      Normal{normal_rank(base,h,l,hidden,eq,power,Sig.sig_range(h))}

def normality(+base: Nat,+h: U32,+l: U32,+hidden: Nat,finite: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},
    power: {Nat.mul(L.pow2(20n),base) == hidden : Nat}) -> Normality<U32.to_nat(Parts.exponent(h)),U32.to_nat(4097),W.rank(base,Parts.mantissa(h,l)),hidden>:
  normality_at(U32.is_lt(Fields.exponent(h),1),base,h,l,hidden,power,Offset.max_pick(Fields.exponent(h),1),Fields.exact(h,finite))

def positive_at(+base: Nat,w: F.W2,pos: N.lt(0n,base),test: {F.W2.nz(w) == True{} : Bool}) -> N.lt(0n,W.rank(base,w)):
  match w:
    case F.W2{+a,+b}:
      %Large.sticky_at(U32.is_zero(a),U32.is_zero(b),U32.to_nat(a),U32.to_nat(b),base,L.u32_is_eq_nat(a,0),L.u32_is_eq_nat(b,0),pos) : {_ == True{} : Bool}
      test

def positive(+base: Nat,+h: U32,+l: U32,pos: N.lt(0n,base),zero: {Packed.zero(h,l) == False{} : Bool},
    native: {F.W2.nz(Parts.mantissa(h,l)) == Bool.not(Packed.zero(h,l)) : Bool}) -> N.lt(0n,W.rank(base,Parts.mantissa(h,l))):
  positive_at(base,Parts.mantissa(h,l),pos,(%Equal.sym(Bool,F.W2.nz(Parts.mantissa(h,l)),Bool.not(Packed.zero(h,l)),native) : {_ == True{} : Bool};
    %Equal.sym(Bool,Packed.zero(h,l),False{},zero) : {Bool.not(_) == True{} : Bool}; {==}))
