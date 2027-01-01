import Base
import ./f64.bend as F
import ./decimal-reader-grid-round-proof.bend as GridRound
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-left-bound-proof.bend as Shift
import ./decimal-reader-left-integral-proof.bend as Integral
import ./decimal-reader-fraction-left-proof.bend as Safe
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-retained-proof.bend as Round
import ./decimal-quotient-word-proof.bend as Word
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def integral(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+out: U32,+k: U32,+w: F.W4,+target: F.W2,
    +n: Nat,+d: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,+goal: F.F64,
    +constants: Normal.Constants<base,half,lim>,+dp: N.lt(0n,d),Dp: N.lt(0n,D),native: Exp.Fits(e,k,out),
    shift: Shift.Shifted<base,lim,w,k>,center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},index: {U32.to_nat(out) == Nat.add(4096n,be) : Nat},
    balance: {Nat.add(Nat.mul(Word.rank(w,base),d),0n) == n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: {Grid.packed(base,lim,s,out,target) == goal : F.F64}) -> {F.round.go(s,out,F.W4.shl(w,k),False{}) == goal : F.F64}:
  Normal.Constants{+word,twice,hw,span,+cut,+limit,+room} = constants
  (floor,exp) = native
  Shift.Shifted{rank,bound} = shift
  +p = L.pow2(U32.to_nat(k))
  +v = F.W4.shl(w,k)
  +bv = Word.rank(v,base)
  +x = U32.to_nat(out)
  +num : {Nat.mul(Word.rank(w,base),d) == n : Nat} = (%N.add_zero(Nat.mul(Word.rank(w,base),d)) : {_ == n : Nat}; balance)
  GridRound.left(base,half,lim,s,out,out,0,v,False{},target,Nat.mul(n,p),d,0n,C,D,a,q,be,goal,
    constants,dp,Dp,{==},dp,{==},(floor,N.add_zero(x)),Equal.sym(Nat,Nat.mul(bv,1n),bv,N.mul_one(bv)),
    Round.round_from_rank(s,out,False{},base,lim,v,word,cut,limit,bound,room),center,index,
    Integral.exact_product(Word.rank(w,base),bv,p,d,n,rank,num),
    Integral.shifted_num(n,U32.to_nat(k),U32.to_nat(e),x,D,C,d,5235n,exp,ratio),inside,emit)

def short(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+out: U32,+k: U32,+w: F.W4,+sticky: Bool,+target: F.W2,
    +n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,+goal: F.F64,
    +cfg: Normal.Constants<base,half,lim>,dp: N.lt(0n,d),Dp: N.lt(0n,D),native: Exp.Fits(e,k,out),
    span: N.le(U32.to_nat(k),63n),shift: Shift.Shifted<base,lim,w,k>,
    center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},index: {U32.to_nat(out) == Nat.add(4096n,be) : Nat},
    balance: {Nat.add(Nat.mul(Word.rank(w,base),d),r) == n : Nat},fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: {Grid.packed(base,lim,s,out,target) == goal : F.F64}) -> {F.round.go(s,out,F.W4.shl(w,k),sticky) == goal : F.F64}:
  Normal.Constants{+word,twice,hw,shift_half,+cut,+limit,+room} = cfg
  Shift.Shifted{rank,bound} = shift
  GridRound.left(base,half,lim,s,e,out,k,w,sticky,target,n,d,r,C,D,a,q,be,goal,cfg,dp,Dp,span,fit,loss,native,rank,
    Round.round_from_rank(s,out,sticky,base,lim,F.W4.shl(w,k),word,cut,limit,bound,room),center,index,balance,ratio,inside,emit)

def result_at(+s: U32,+out: U32,+v: F.W4,+sticky: Bool,+r: Nat,+goal: F.F64,
    loss: {sticky == Nat.is_lt(0n,r) : Bool},zero: {r == 0n : Nat},take: {F.round.go(s,out,v,False{}) == goal : F.F64}) ->
    {F.round.go(s,out,v,sticky) == goal : F.F64}:
  +no = Equal.trans(Bool,sticky,Nat.is_lt(0n,r),False{},loss,
    Equal.cong(Nat,Bool,t => Nat.is_lt(0n,t),r,0n,zero))
  %Equal.sym(Bool,sticky,False{},no) : {F.round.go(s,out,v,_) == goal : F.F64}
  take

def exact(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+out: U32,+k: U32,+w: F.W4,+sticky: Bool,+target: F.W2,
    +n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,+goal: F.F64,
    +constants: Normal.Constants<base,half,lim>,dp: N.lt(0n,d),Dp: N.lt(0n,D),native: Exp.Fits(e,k,out),
    safe: Safe.Safe<U32.to_nat(k),r>,shift: Shift.Shifted<base,lim,w,k>,
    center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},index: {U32.to_nat(out) == Nat.add(4096n,be) : Nat},
    balance: {Nat.add(Nat.mul(Word.rank(w,base),d),r) == n : Nat},fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: {Grid.packed(base,lim,s,out,target) == goal : F.F64}) -> {F.round.go(s,out,F.W4.shl(w,k),sticky) == goal : F.F64}:
  match safe:
    case Safe.Short{span}:
      short(base,half,lim,s,e,out,k,w,sticky,target,n,d,r,C,D,a,q,be,goal,constants,dp,Dp,native,span,shift,center,index,balance,fit,loss,ratio,inside,emit)
    case Safe.Exact{+zero}:
      result_at(s,out,F.W4.shl(w,k),sticky,r,goal,loss,zero,
        integral(base,half,lim,s,e,out,k,w,target,n,d,C,D,a,q,be,goal,constants,dp,Dp,native,shift,center,index,
          Equal.trans(Nat,Nat.add(Nat.mul(Word.rank(w,base),d),0n),Nat.add(Nat.mul(Word.rank(w,base),d),r),n,
            Equal.cong(Nat,Nat,t => Nat.add(Nat.mul(Word.rank(w,base),d),t),0n,r,Equal.sym(Nat,r,0n,zero)),balance),ratio,inside,emit))
