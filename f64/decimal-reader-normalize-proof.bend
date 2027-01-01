import Base
import ./f64.bend as F
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-reader-fraction-positive-proof.bend as Positive
import ./decimal-reader-word-band-proof.bend as WordBand
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-normalize-position-proof.bend as Pos
import ./decimal-reader-normalize-move-proof.bend as Move
import ./decimal-reader-normalize-left-proof.bend as Left
import ./decimal-reader-normalize-right-proof.bend as Right
import ./decimal-reader-right-route-proof.bend as Head
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-plan-proof.bend as Plan
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-under-proof.bend as Under
import ./decimal-quotient-word-proof.bend as W
import ./round-increment-proof.bend as Inc
import ../bytes/append-proof.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Constants<-base: Nat,-half: Nat,-lim: Nat> is Data:
  Config{normal: Normal.Constants<base,half,lim>,bp: N.lt(0n,base),hp: N.lt(0n,half),room: N.lt(6142n,base),
    square: {L.pow2(64n) == Wide.square(base) : Nat},cube: {L.pow2(96n) == Wide.cube(base) : Nat},
    cap: {L.pow2(128n) == Wide.capacity(base) : Nat},limit: {L.pow2(117n) == Nat.mul(lim,Wide.cube(base)) : Nat}}

type Target<-base: Nat,-lim: Nat,-s: U32,-C: Nat,-D: Nat,-be: Nat,-goal: F.F64> is Type:
  Aim{target: F.W2,a: Nat,q: Nat,center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},
    cell: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),finite: N.le(be,2046n),
    emit: @+e: U32 -> {U32.to_nat(e) == Nat.add(4096n,be) : Nat} -> {Grid.packed(base,lim,s,e,target) == goal : F.F64}}

def radix_word(+base: Nat,+half: Nat,+lim: Nat,cfg: Normal.Constants<base,half,lim>) -> {L.pow2(32n) == base : Nat}:
  Normal.Constants{word,twice,hw,span,cut,power,room} = cfg
  word

def base_pos(+base: Nat,+half: Nat,+lim: Nat,cfg: Constants<base,half,lim>) -> N.lt(0n,base):
  Config{normal,bp,hp,room,square,cube,cap,limit} = cfg
  bp

def actual_head(+w: F.W4,+top: U32,found: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},cmp: {U32.cmp(top,116) == EQ{} : Cmp}) ->
    {F.W4.msb(w) == Some{116} : Maybe<&2,U32>}:
  +ok = Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(top,116),EQ{},cmp)
  Equal.trans(Maybe<&2,U32>,F.W4.msb(w),Some{top},Some{116},found,
    Equal.cong(U32,Maybe<&2,U32>,t => Some{t},top,116,U.u32_eq_true(top,116,ok)))

def stable_index(+x: Nat,+be: Nat,high: N.le(4097n,x),place: Pos.Position<116n,x,be>) -> {x == Nat.add(4096n,be) : Nat}:
  match place:
    case Pos.Normal{bound,above}: Pos.stable(x,be,bound)
    case Pos.Clipped{span,minimum}:
      %Equal.sym(Nat,be,1n,minimum) : {x == Nat.add(4096n,_) : Nat}
      Pos.at_floor(x,high,span)

def move_at(+base: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+be: Nat,
    bp: N.lt(0n,base),pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    small: N.lt(U32.to_nat(top),116n),high: N.le(4097n,U32.to_nat(e)),place: Pos.Position<U32.to_nat(top),U32.to_nat(e),be>) -> Move.Move<s,e,top,w,sticky,be>:
  match place:
    case Pos.Normal{index,above}:
      Move.normal(base,s,e,top,w,sticky,be,bp,pos,head,small,above,index)
    case Pos.Clipped{span,minimum}:
      Move.limited(base,s,e,top,w,sticky,be,bp,pos,head,small,high,span,minimum)

def moved(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+goal: F.F64,+n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+be: Nat,
    constants: Constants<base,half,lim>,high: N.le(4097n,U32.to_nat(e)),dp: N.lt(0n,d),Dp: N.lt(0n,D),
    hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},ready: Raw.Ready<e,W.rank(w,base),r>,
    balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    target: Target<base,lim,s,C,D,be,goal>,step: Move.Move<s,e,top,w,sticky,be>) -> {F.under(s,e,w,sticky) == goal : F.F64}:
  Config{normal,bp,hp,room,square,cube,cap,limit} = constants
  Aim{+m,+a,+q,center,cell,finite,emit} = target
  Move.Chosen{+out,+k,index,fits,shift_room,span,step_eq} = step
  Left.exact(base,half,lim,s,e,out,top,k,w,sticky,m,goal,n,d,r,C,D,a,q,be,normal,cap,limit,bp,square,cube,dp,Dp,high,shift_room,hi,span,ready,fits,step_eq,center,index,balance,fit,loss,ratio,cell,emit)

# Keep the rank powers folded when moving between the branch certificates (bendlang/bend#1071).
def power_at(+bits: Nat,+x: Nat,+y: Nat,exact: {L.pow2(bits) == x : Nat},eq: {x == y : Nat}) -> {L.pow2(bits) == y : Nat}:
  Equal.trans(Nat,L.pow2(bits),x,y,exact,eq)

def stable_bound(+rank: Nat,+t: Nat,+k: Nat,+limit: Nat,eq: {1n+t == k : Nat},
    power: {L.pow2(k) == limit : Nat},bound: N.lt(rank,L.pow2(1n+t))) -> N.lt(rank,limit):
  +same = Equal.trans(Nat,L.pow2(1n+t),L.pow2(k),limit,Equal.cong(Nat,Nat,v => L.pow2(v),1n+t,k,eq),power)
  %same : N.lt(rank,_)
  bound

def top_case(cmp: Cmp,+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+goal: F.F64,
    +n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+be: Nat,+constants: Constants<base,half,lim>,
    +seen: {U32.cmp(top,116) == cmp : Cmp},+route: {U32.is_lt(e,4097) == False{} : Bool},+high: N.le(4097n,U32.to_nat(e)),dp: N.lt(0n,d),Dp: N.lt(0n,D),
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},pos: N.lt(0n,W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),
    fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},ready: Raw.Ready<e,W.rank(w,base),r>,
    balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    target: Target<base,lim,s,C,D,be,goal>,place: Pos.Position<U32.to_nat(top),U32.to_nat(e),be>) -> {F.norm.go(F.Norm{s,e,w,sticky}) == goal : F.F64}:
  match cmp constants target place:
    case LT{} +cfg aim next:
      +lt = Equal.cong(Cmp,Bool,Cmp.is_lt,U32.cmp(top,116),LT{},seen)
      +small : N.lt(U32.to_nat(top),116n) = (%L.u32_is_lt_nat(top,116) : {_ == True{} : Bool}; lt)
      %Under.unshifted(s,e,w,sticky,route) : {_ == goal : F.F64}
      moved(base,half,lim,s,e,top,w,sticky,goal,n,d,r,C,D,be,cfg,high,dp,Dp,hi,fit,loss,ready,balance,ratio,aim,
        move_at(base,s,e,top,w,sticky,be,base_pos(base,half,lim,cfg),pos,head,small,high,next))
    case EQ{} Config{normal,bp,hp,room,square,cube,cap,limit} Aim{+m,+a,+q,center,cell,finite,emit} next:
      +is_eq = Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(top,116),EQ{},seen)
      +same = U.u32_eq_true(top,116,is_eq)
      +rk = W.rank(w,base)
      +t_eq : {U32.to_nat(top) == 116n : Nat} = Equal.cong(U32,Nat,v => U32.to_nat(v),top,116,same)
      +bound = stable_bound(rk,U32.to_nat(top),117n,Nat.mul(lim,Nat.mul(Nat.mul(base,base),base)),
        Equal.cong(Nat,Nat,v => 1n+v,U32.to_nat(top),116n,t_eq),power_at(117n,Nat.mul(lim,Wide.cube(base)),Nat.mul(lim,Nat.mul(Nat.mul(base,base),base)),limit,{==}),hi)
      +idx = stable_index(U32.to_nat(e),be,high,(%t_eq : Pos.Position<_,U32.to_nat(e),be>; next))
      Right.stable(base,half,lim,s,e,w,sticky,m,goal,n,d,r,C,D,a,q,be,normal,bp,dp,Dp,high,bound,actual_head(w,top,head,seen),pos,fit,loss,center,idx,balance,ratio,cell,emit)
    case GT{} Config{+normal,bp,hp,room,square,cube,cap,limit} Aim{+m,+a,+q,center,cell,finite,emit} Pos.Normal{index,above}:
      +word = radix_word(base,half,lim,normal)
      +right = Equal.cong(Cmp,Bool,Cmp.is_gt,U32.cmp(top,116),GT{},seen)
      Equal.trans(F.F64,F.norm.go(F.Norm{s,e,w,sticky}),F.under(s,e,w,sticky),goal,
        Equal.sym(F.F64,F.under(s,e,w,sticky),F.norm.go(F.Norm{s,e,w,sticky}),Under.unshifted(s,e,w,sticky,route)),
        Right.right(base,half,lim,s,e,top,w,sticky,m,goal,n,d,r,C,D,a,q,be,normal,word,
          power_at(64n,Wide.square(base),Nat.mul(base,base),square,{==}),room,hp,dp,Dp,
          power_at(117n,Nat.mul(lim,Wide.cube(base)),Nat.mul(lim,Nat.mul(Nat.mul(base,base),base)),limit,{==}),
          head,pos,hi,route,right,fit,loss,index,finite,center,balance,ratio,cell,emit))
    case GT{} _ _ Pos.Clipped{span,minimum}:
      +right = Equal.cong(Cmp,Bool,Cmp.is_gt,U32.cmp(top,116),GT{},seen)
      Empty.absurd({F.norm.go(F.Norm{s,e,w,sticky}) == goal : F.F64},Pos.no_right(U32.to_nat(e),U32.to_nat(top),high,Head.greater(top,116,right),span))

def with_top(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+goal: F.F64,
    +n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,constants: Constants<base,half,lim>,
    +route: {U32.is_lt(e,4097) == False{} : Bool},+pos: N.lt(0n,W.rank(w,base)),+fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    ready: Raw.Ready<e,W.rank(w,base),r>,+balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},+Dp: N.lt(0n,D),
    +ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    plan: Plan.GridPlan<base,lim,s,C,D,goal>,measurement: WordBand.At<W.rank(w,base),F.W4.msb(w)>) -> {F.norm.go(F.Norm{s,e,w,sticky}) == goal : F.F64}:
  match plan measurement:
    case _ WordBand.Unset{rank,seen}:
      Empty.absurd({F.norm.go(F.Norm{s,e,w,sticky}) == goal : F.F64},N.lt_irrefl(0n)((%rank : N.lt(0n,_); pos)))
    case Plan.GridPlan{+m,+a,+q,+be,+center,cell,physical,finite,emit} WordBand.Seen{+top,+floor,+index,head,low,+hi,cap}:
      +x = U32.to_nat(e)
      +t = U32.to_nat(top)
      +rk = W.rank(w,base)
      +high : N.le(4097n,x) = N.le_of_not_lt(x,4097n,(%L.u32_is_lt_nat(e,4097) : {_ == False{} : Bool}; route))
      +dp = N.lt_of_le_of_lt(0n,r,d,N.zero_le(r),fit)
      +band = Band.floor_band(rk,n,d,r,floor,balance,low,hi,fit)
      place = Pos.exact(n,d,x,q,C,D,a,be,floor,dp,Dp,center,ratio,band,physical)
      top_case(U32.cmp(top,116),base,half,lim,s,e,top,w,sticky,goal,n,d,r,C,D,be,constants,{==},route,high,dp,Dp,head,pos,
        (%Equal.sym(Nat,t,floor,index) : N.lt(rk,L.pow2(1n+_)); hi),fit,loss,ready,balance,ratio,
        Aim{m,a,q,center,cell,finite,emit},(%Equal.sym(Nat,t,floor,index) : Pos.Position<_,x,be>; place))

def shifted(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+C: Nat,+D: Nat,+goal: F.F64,+e: U32,+w: F.W4,+sticky: Bool,
    +constants: Constants<base,half,lim>,+Dp: N.lt(0n,D),Cp: N.lt(0n,C),min: N.le(D,Nat.mul(C,L.pow2(1075n))),
    route: {U32.is_lt(e,4097) == False{} : Bool},plan: Plan.GridPlan<base,lim,s,C,D,goal>,
    input: Raw.Exact<base,e,w,sticky,C,D,5235n>) -> {F.norm.go(F.Norm{s,e,w,sticky}) == goal : F.F64}:
  Config{normal,bp,hp,room,square,cube,cap,limit} = constants
  Raw.Exact{+n,+d,+r,+balance,+fit,loss,+ratio,+ready} = input
  with_top(base,half,lim,s,e,w,sticky,goal,n,d,r,C,D,constants,route,
    Positive.exact(base,e,w,sticky,C,D,5235n,n,d,r,Dp,Cp,min,{==},balance,fit,ratio,ready),fit,loss,ready,balance,Dp,ratio,plan,
    WordBand.exact(base,w,radix_word(base,half,lim,normal),
      power_at(64n,Wide.square(base),Nat.mul(base,base),square,{==}),
      power_at(96n,Wide.cube(base),Nat.mul(Nat.mul(base,base),base),cube,{==})))

def exact(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+C: Nat,+D: Nat,+goal: F.F64,+e: U32,+w: F.W4,+sticky: Bool,
    +constants: Constants<base,half,lim>,Dp: N.lt(0n,D),Cp: N.lt(0n,C),min: N.le(D,Nat.mul(C,L.pow2(1075n))),
    plan: Plan.GridPlan<base,lim,s,C,D,goal>,input: Raw.Exact<base,e,w,sticky,C,D,5235n>) -> {F.under(s,e,w,sticky) == goal : F.F64}:
  Config{normal,bp,hp,room,square,cube,cap,limit} = constants
  Raw.route(U32.is_lt(e,4097),base,s,e,w,sticky,C,D,5235n,goal,{==},radix_word(base,half,lim,normal),bp,input,
    x => q => lost => gate => value => shifted(base,half,lim,s,C,D,goal,x,q,lost,constants,Dp,Cp,min,gate,plan,value))
