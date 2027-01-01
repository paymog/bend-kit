import Base
import ./f64.bend as F
import ./decimal-reader-left-replay-proof.bend as Replay
import ./decimal-reader-left-bound-proof.bend as Shift
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-reader-fraction-left-proof.bend as Safe
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-quotient-word-proof.bend as W
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exact(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+out: U32,+top: U32,+k: U32,+w: F.W4,+sticky: Bool,+target: F.W2,+goal: F.F64,
    +n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,
    +constants: Normal.Constants<base,half,lim>,cap: {L.pow2(128n) == Wide.capacity(base) : Nat},lim117: {L.pow2(117n) == Nat.mul(lim,Wide.cube(base)) : Nat},
    bp: N.lt(0n,base),two: {L.pow2(64n) == Wide.square(base) : Nat},three: {L.pow2(96n) == Wide.cube(base) : Nat},
    dp: N.lt(0n,d),Dp: N.lt(0n,D),high: N.le(4097n,U32.to_nat(e)),room: N.le(U32.to_nat(k),U32.to_nat(U32.sub(e,4097))),
    +hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),+span: N.le(Nat.add(U32.to_nat(top),U32.to_nat(k)),116n),
    ready: Raw.Ready<e,W.rank(w,base),r>,native: Exp.Fits(e,k,out),
    step: {F.under(s,e,w,sticky) == F.round.go(s,out,F.W4.shl(w,k),sticky) : F.F64},
    center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},+index: {U32.to_nat(out) == Nat.add(4096n,be) : Nat},
    balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: @+v: U32 -> {U32.to_nat(v) == Nat.add(4096n,be) : Nat} -> {Grid.packed(base,lim,s,v,target) == goal : F.F64}) ->
    {F.under(s,e,w,sticky) == goal : F.F64}:
  Normal.Constants{+word,twice,half_word,half_span,cut,limit,word_room} = constants
  +v = W.rank(w,base)
  +t = U32.to_nat(top)
  +j = U32.to_nat(k)
  +outcome = F.round.go(s,out,F.W4.shl(w,k),sticky)
  Equal.trans(F.F64,F.under(s,e,w,sticky),outcome,goal,step,
    Replay.exact(base,half,lim,s,e,out,k,w,sticky,target,n,d,r,C,D,a,q,be,goal,constants,dp,Dp,native,
      Safe.exact(e,v,t,j,r,ready,high,room,hi,span),Shift.exact(base,lim,w,k,t,word,bp,two,three,cap,lim117,hi,span),center,index,balance,fit,loss,ratio,inside,emit(out,index)))
