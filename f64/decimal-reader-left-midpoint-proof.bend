import Base
import ./f64.bend as F
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-binade-proof.bend as Binade
import ./decimal-reader-grid-index-proof.bend as Index
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-target-proof.bend as Target
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-norm-exponent-proof.bend as Fits
import ./decimal-retained-proof.bend as Round
import ./decimal-quotient-word-proof.bend as Word
import ./round-increment-proof.bend as Inc
import ./round-unit-add-proof.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cell_at(+base: Nat,+e: U32,+shift: U32,+out: U32,+n: Nat,+d: Nat,+h: U32,+l: U32,
    +C: Nat,+D: Nat,+a: Nat,+q: Nat,+bias: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),count: N.le(U32.to_nat(shift),63n),native: Fits.Fits(e,shift,out),
    bias_eq: {bias == 5235n : Nat},exp: {U32.to_nat(out) == Nat.add(4096n,U32.to_nat(U.exp_word(h))) : Nat},
    center: {Nat.add(a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},
    cross: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat},
    proof: Mid.NormalCell(Grid.even(base,F.W2{U.sig_word(h),l}),Inc.decode(base,F.W2{U.sig_word(h),l}),C,D,a,q)) ->
    Grid.cell_at(base,F.W2{U.sig_word(h),l},n,Binade.edge(d,1n+Normal.remaining(shift))):
  +target : F.W2 = F.W2{U.sig_word(h),l}
  +m = Inc.decode(base,target)
  +k : Nat = 1n+Normal.remaining(shift)
  +x = U32.to_nat(e)
  +at = Mid.scale_eq(a,q,x,k,U32.to_nat(U.exp_word(h)),U32.to_nat(out),center,exp,Index.left(e,shift,out,count,native))
  +eq : {Nat.add(a,bias) == Nat.add(k,Nat.add(x,q)) : Nat} = (
    %Equal.sym(Nat,bias,5235n,bias_eq) : {Nat.add(a,_) == Nat.add(k,Nat.add(x,q)) : Nat}; at)
  Mid.with_rank(base,m,C,D,a,q,bias,x,k,n,d,target,{==},dp,Dp,cross,eq,proof)

def round_at(+base: Nat,+half: Nat,+lim: Nat,+e: U32,+shift: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+n: Nat,+h: U32,+l: U32,
    +C: Nat,+D: Nat,+a: Nat,+q: Nat,+out: U32,+bias: Nat,
    constants: Normal.Constants<base,half,lim>,word: {L.pow2(32n) == base : Nat},limit: {L.pow2(21n) == lim : Nat},
    +dp: N.lt(0n,d),Dp: N.lt(0n,D),+count: N.le(U32.to_nat(shift),63n),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    rank: {Word.rank(F.W4.shl(w,shift),base) == Nat.mul(Word.rank(w,base),L.pow2(U32.to_nat(shift))) : Nat},
    rounded: Round.Rounded(Bits.sign(h),out,sticky,base,lim,F.W4.shl(w,shift)),
    native: Fits.Fits(e,shift,out),balance: {Nat.add(Nat.mul(Word.rank(w,base),d),r) == n : Nat},
    bias_eq: {bias == 5235n : Nat},
    finite: N.lt(U32.to_nat(U.exp_word(h)),U32.to_nat(2047)),+exp: {U32.to_nat(out) == Nat.add(4096n,U32.to_nat(U.exp_word(h))) : Nat},
    center: {Nat.add(a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},
    cross: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat},
    proof: Mid.NormalCell(Grid.even(base,F.W2{U.sig_word(h),l}),Inc.decode(base,F.W2{U.sig_word(h),l}),C,D,a,q)) ->
    {F.round.go(Bits.sign(h),out,F.W4.shl(w,shift),sticky) == F.F64{h,l} : F.F64}:
  +s = Bits.sign(h)
  +target : F.W2 = F.W2{U.sig_word(h),l}
  +goal : F.F64 = F.F64{h,l}
  Normal.rank_of(base,half,lim,s,out,shift,w,sticky,d,r,goal,constants,count,dp,fit,loss,rank,rounded,
    Grid.left(base,lim,s,out,shift,Word.rank(w,base),d,r,goal,n,target,balance,
      cell_at(base,e,shift,out,n,d,h,l,C,D,a,q,bias,dp,Dp,count,native,bias_eq,exp,center,cross,proof),Target.normal(base,lim,out,h,l,word,limit,finite,exp)))
