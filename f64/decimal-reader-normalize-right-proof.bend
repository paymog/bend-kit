import Base
import ./f64.bend as F
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-right-route-proof.bend as Right
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-normalize-position-proof.bend as Position
import ./decimal-reader-grid-round-proof.bend as RoundAt
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-quotient-word-proof.bend as W
import ./decimal-retained-proof.bend as Round
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def right(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+target: F.W2,+goal: F.F64,
    +n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,
    constants: Normal.Constants<base,half,lim>,+word: {L.pow2(32n) == base : Nat},square: {L.pow2(64n) == Nat.mul(base,base) : Nat},
    bp: N.lt(6142n,base),hp: N.lt(0n,half),+dp: N.lt(0n,d),Dp: N.lt(0n,D),power: {L.pow2(117n) == Nat.mul(lim,Nat.mul(Nat.mul(base,base),base)) : Nat},
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},pos: N.lt(0n,W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),
    route: {U32.is_lt(e,4097) == False{} : Bool},+right: {U32.is_gt(top,116) == True{} : Bool},fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    +index: {Nat.add(U32.to_nat(top),U32.to_nat(e)) == Nat.add(be,4212n) : Nat},finite: N.le(be,2046n),
    center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: @+out: U32 -> {U32.to_nat(out) == Nat.add(4096n,be) : Nat} -> {Grid.packed(base,lim,s,out,target) == goal : F.F64}) ->
    {F.under(s,e,w,sticky) == goal : F.F64}:
  +k = Right.amount(top)
  +out = U32.add(e,k)
  +t = U32.to_nat(top)
  +width = N.le_of_lt(116n,t,Right.greater(top,116,right))
  +room = Position.right_room(e,top,be,base,width,index,finite,bp)
  +out_index = Mid.exponent(e,top,be,base,word,room,Right.width(top,width),index)
  Right.exact(base,half,lim,s,e,top,w,sticky,d,r,goal,constants,word,hp,dp,power,head,pos,hi,route,right,fit,loss,
    RoundAt.right_expected(base,lim,s,e,out,k,w,target,n,d,r,C,D,a,q,be,goal,word,square,dp,Dp,room,center,out_index,{==},balance,ratio,inside,emit(out,out_index)))

def straight(+s: U32,+e: U32,+w: F.W4,+sticky: Bool,nz: {F.W4.nz(w) == True{} : Bool},head: {F.W4.msb(w) == Some{116} : Maybe<&2,U32>}) ->
    {F.norm.go(F.Norm{s,e,w,sticky}) == F.round.go(s,e,w,sticky) : F.F64}:
  +out = F.round.go(s,e,w,sticky)
  %Equal.sym(Bool,F.W4.nz(w),True{},nz) : {F.norm.z(_,s,e,w,sticky) == out : F.F64}
  %Equal.sym(Maybe<&2,U32>,F.W4.msb(w),Some{116},head) : {F.norm.top(_,s,e,w,sticky) == out : F.F64}
  {==}

def stable(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+target: F.W2,+goal: F.F64,
    +n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,
    +constants: Normal.Constants<base,half,lim>,bp: N.lt(0n,base),dp: N.lt(0n,d),Dp: N.lt(0n,D),
    high: N.le(4097n,U32.to_nat(e)),bound: N.lt(W.rank(w,base),Nat.mul(lim,Nat.mul(Nat.mul(base,base),base))),
    head: {F.W4.msb(w) == Some{116} : Maybe<&2,U32>},pos: N.lt(0n,W.rank(w,base)),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},+index: {U32.to_nat(e) == Nat.add(4096n,be) : Nat},
    balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: @+out: U32 -> {U32.to_nat(out) == Nat.add(4096n,be) : Nat} -> {Grid.packed(base,lim,s,out,target) == goal : F.F64}) ->
    {F.norm.go(F.Norm{s,e,w,sticky}) == goal : F.F64}:
  Normal.Constants{word,twice,half_word,span,cut,limit,room} = constants
  +v = W.rank(w,base)
  +out = F.round.go(s,e,w,sticky)
  Equal.trans(F.F64,F.norm.go(F.Norm{s,e,w,sticky}),out,goal,straight(s,e,w,sticky,Right.word_nz(base,w,bp,pos),head),
    RoundAt.left(base,half,lim,s,e,e,0,w,sticky,target,n,d,r,C,D,a,q,be,goal,constants,dp,Dp,{==},fit,loss,
      (high,N.add_zero(U32.to_nat(e))),Equal.sym(Nat,Nat.mul(v,1n),v,N.mul_one(v)),
      Round.round_from_rank(s,e,sticky,base,lim,w,word,cut,limit,bound,room),center,index,balance,ratio,inside,emit(e,index)))
