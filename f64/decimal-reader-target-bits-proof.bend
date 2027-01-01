import Base
import ./f64.bend as F
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-round-cell-proof.bend as Low
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./round-adjust-add-proof.bend as Adjust
import ./decimal-printer-mantissa-proof.bend as Mantissa
import ./decimal-limb-proof.bend as Big
import ./round-significand-proof.bend as Sig
import ./round-increment-proof.bend as Inc
import ./round-unit-add-proof.bend as U
import ./decimal-order-proof.bend as Canon
import ../bits/field-proof.bend as Field
import ../bits/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bit_tests(b: Nat,fit: N.lt(b,2n)) -> {Bool.not(Nat.is_eq(b,1n)) == Nat.is_eq(b,0n) : Bool}:
  match b:
    case 0n: {==}
    case 1n: {==}
    case 2n+j: Empty.absurd({Bool.not(Nat.is_eq(2n+j,1n)) == Nat.is_eq(2n+j,0n) : Bool},N.lt_zero(j)(fit))

def low_word(+x: U32,+k: U32,+b: Nat,+mask: U32,width: {U32.to_nat(k) == b : Nat},bits: {Bits.mask(k) == mask : U32}) ->
    {U32.to_nat(U32.and(x,mask)) == Nat.mod(U32.to_nat(x),L.pow2(b)) : Nat}:
  U32{+w} = x
  %bits : {U32.to_nat(U32.and(U32{w},_)) == Nat.mod(U32.to_nat(U32{w}),L.pow2(b)) : Nat}
  %width : {U32.to_nat(U32.and(U32{w},Bits.mask(k))) == Nat.mod(U32.to_nat(U32{w}),L.pow2(_)) : Nat}
  %Equal.sym(U32,U32.and(U32{w},Bits.mask(k)),U32{Field.low(32n,U32.to_nat(k),w)},Field.and_mask_word(U32{w},k)) :
    {U32.to_nat(_) == Nat.mod(U32.to_nat(U32{w}),L.pow2(U32.to_nat(k))) : Nat}
  Field.low_mod(32n,U32.to_nat(k),w)

def parity(+base: Nat,+half: Nat,+a: U32,+b: U32,radix: {Nat.double(half) == base : Nat}) ->
    {Grid.even(base,F.W2{a,b}) == Packed.parity(b) : Bool}:
  +x = U32.and(b,1)
  +m = Nat.mod(U32.to_nat(b),2n)
  +n = U32.to_nat(x)
  +odd = Cell.odd(Inc.decode(base,F.W2{a,b}))
  +r = Cell.odd(U32.to_nat(b))
  +lo = low_word(b,1,1n,1,{==},{==})
  +lim : N.lt(m,2n) = (%lo : N.lt(_,2n); Big.low_bound(b,1,1n,1,{==},{==}))
  +z = Equal.trans(Bool,Bool.not(odd),Bool.not(r),Nat.is_eq(m,0n),
    Equal.cong(Bool,Bool,Bool.not,odd,r,Low.parity(base,half,a,b,radix)),bit_tests(m,lim))
  Equal.trans(Bool,Bool.not(odd),Nat.is_eq(m,0n),U32.is_zero(x),z,
    Equal.trans(Bool,Nat.is_eq(m,0n),Nat.is_eq(n,0n),U32.is_zero(x),
      Equal.cong(Nat,Bool,t => Nat.is_eq(t,0n),m,n,Equal.sym(Nat,n,m,lo)),Equal.sym(Bool,U32.is_eq(x,0),Nat.is_eq(n,0n),L.u32_is_eq_nat(x,0))))

def rank_only(+base: Nat,+radix: Nat,+h: U32,+l: U32,proof:
    {Big.value(radix,Mantissa.limbs(h,l)) == Inc.decode(base,F.W2{h,l}) : Nat} & Canon.canonical(Mantissa.limbs(h,l),radix)) ->
    {Big.value(radix,Mantissa.limbs(h,l)) == Inc.decode(base,F.W2{h,l}) : Nat}:
  (equal,_) = proof
  equal

def value(+base: Nat,+radix: Nat,+h: U32,+l: U32,
    half: {L.pow2(16n) == radix : Nat},word: {L.pow2(32n) == base : Nat},square: {Nat.mul(radix,radix) == base : Nat},pos: N.lt(0n,radix)) ->
    {Big.value(radix,Packed.coeff(h,l)) == Inc.decode(base,F.W2{Fields.high(h),l}) : Nat}:
  rank_only(base,radix,Fields.high(h),l,Mantissa.exact(Fields.high(h),l,radix,base,half,word,square,pos))

def above_at(+base: Nat,+h: U32,+l: U32,+a: Nat,+m: Nat,cap_pos: N.lt(0n,base),
    sig: {U32.to_nat(U.sig_word(h)) == Nat.add(a,U32.to_nat(Sig.fraction(h))) : Nat},low: {Nat.mul(a,base) == m : Nat},
    nz: {Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l)) == False{} : Bool}) -> N.lt(m,Inc.decode(base,F.W2{U.sig_word(h),l})):
  +f = U32.to_nat(Sig.fraction(h))
  +v = U32.to_nat(l)
  +x = Nat.mul(a,base)
  +w = Nat.add(Nat.mul(f,base),v)
  +rank = Inc.decode(base,F.W2{U.sig_word(h),l})
  +sum = Equal.trans(Nat,rank,Nat.add(Nat.mul(Nat.add(a,f),base),v),Nat.add(x,w),
    Equal.cong(Nat,Nat,t => Nat.add(Nat.mul(t,base),v),U32.to_nat(U.sig_word(h)),Nat.add(a,f),sig),
    Equal.trans(Nat,Nat.add(Nat.mul(Nat.add(a,f),base),v),Nat.add(Nat.add(x,Nat.mul(f,base)),v),Nat.add(x,w),
      Equal.cong(Nat,Nat,t => Nat.add(t,v),Nat.mul(Nat.add(a,f),base),Nat.add(x,Nat.mul(f,base)),N.add_mul(a,f,base)),N.add_assoc(x,Nat.mul(f,base),v)))
  %low : N.lt(_,rank)
  %Equal.sym(Nat,rank,Nat.add(x,w),sum) : N.lt(x,_)
  %N.add_zero(x) : N.lt(_,Nat.add(x,w))
  N.add_lt_add_left(0n,w,x,Packed.sum_positive(U32.is_zero(Sig.fraction(h)),U32.is_zero(l),Sig.fraction(h),l,base,{==},{==},nz,cap_pos))

def normal_above(+base: Nat,+h: U32,+l: U32,cap_pos: N.lt(0n,base),word: {L.pow2(32n) == base : Nat},
    nz: {Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l)) == False{} : Bool}) -> N.lt(L.pow2(52n),Inc.decode(base,F.W2{U.sig_word(h),l})):
  +hid = L.pow2(20n)
  +x = U32.to_nat(1048576)
  +m = L.pow2(52n)
  +low : {Nat.mul(hid,base) == m : Nat} = Equal.trans(Nat,Nat.mul(hid,base),Nat.mul(x,base),m,
    Equal.cong(Nat,Nat,t => Nat.mul(t,base),hid,x,Equal.sym(Nat,x,hid,Adjust.one_significand())),Packed.hidden_power(base,word))
  above_at(base,h,l,hid,m,cap_pos,Sig.sig_value(h),low,nz)
