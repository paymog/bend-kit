import Base
import ./f64.bend as F
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-division-exact-proof.bend as Div
import ./decimal-reader-grid-index-proof.bend as Index
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-reader-target-proof.bend as Target
import ./decimal-reader-emit-proof.bend as Emit
import ./round-significand-proof.bend as Sig
import ./round-adjust-add-proof.bend as Adjust
import ./round-increment-proof.bend as Inc
import ./round-unit-add-proof.bend as U
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def sub_emit(+base: Nat,+lim: Nat,+h: U32,+l: U32,
    word: {L.pow2(32n) == base : Nat},limit: {L.pow2(21n) == lim : Nat},zero_exp: {U.exp_word(h) == 0 : U32}) ->
    {Grid.packed(base,lim,Bits.sign(h),4097,F.W2{Sig.fraction(h),l}) == F.F64{h,l} : F.F64}:
  +a = Sig.fraction(h)
  +f = U32.to_nat(a)
  +lo = Sig.fraction_room(h)
  +w : N.lt(f,U32.to_nat(1048576)) = (%Equal.sym(Nat,U32.to_nat(1048576),L.pow2(20n),Adjust.one_significand()) : N.lt(f,_); lo)
  +rank : N.lt(f,lim) = (%limit : N.lt(f,_); N.lt_trans(f,L.pow2(20n),L.pow2(21n),lo,Field.pow2_lt(20n,21n,{==})))
  Emit.subnormal(base,lim,h,l,Target.rank_bound(base,lim,a,l,word,rank),Target.low_flag(a,1048576,w),zero_exp)

def floor_at(+base: Nat,+lim: Nat,+e: U32,+n: Nat,+d: Nat,+target: F.W2,+h: U32,+l: U32,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+bias: Nat,
    square: {L.pow2(64n) == Nat.mul(base,base) : Nat},dp: N.lt(0n,d),Dp: N.lt(0n,D),fit: N.le(U32.to_nat(e),4097n),
    bias_eq: {bias == 5235n : Nat},center: {Nat.add(a,1075n) == Nat.add(1n,q) : Nat},
    cross: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat},
    proof: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: {Grid.packed(base,lim,Bits.sign(h),4097,target) == F.F64{h,l} : F.F64}) -> Div.LowCell<base,lim,Bits.sign(h),e,n,d,F.F64{h,l}>:
  +x = U32.to_nat(e)
  +k = Nat.add(64n,U32.to_nat(U32.sub(4097,e)))
  +at = Mid.scale_eq(a,q,x,k,1n,4097n,center,{==},Index.clipped(e,fit))
  +eq : {Nat.add(a,bias) == Nat.add(k,Nat.add(x,q)) : Nat} = (
    %Equal.sym(Nat,bias,5235n,bias_eq) : {Nat.add(a,_) == Nat.add(k,Nat.add(x,q)) : Nat}; at)
  Grid.floor(base,lim,Bits.sign(h),e,n,d,F.F64{h,l},target,square,
    Mid.with_rank(base,Inc.decode(base,target),C,D,a,q,bias,x,k,n,d,target,{==},dp,Dp,cross,eq,proof),emit)
