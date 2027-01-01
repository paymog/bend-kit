import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-frontier-radius-proof.bend as Radius
import ./myers-frontier-search-proof.bend as Search
import ./myers-round-replay-proof.bend as R
import ../lemmas/perfect.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Found<-step: U32 -> Nat -> C.Words() -> C.Words() -> R.State -> Data,-deadline: Nat,-slack: Nat,-g: T.Geo,-cap: Nat,-out: R.State> is Data:
  Found{r: U32,tail: Nat,prior_f: C.Words(),prior_b: C.Words(),mid: R.State,
    on_time: N.le(U32.to_nat(r),deadline),room: Radius.RoundLimits<g,r,tail,slack,cap>,
    evidence: step(r,1n+Nat.add(tail,slack),prior_f,prior_b,mid),
    front: C.Words(),back: C.Words(),p: T.Pt,hit: {mid == R.State{front,back,Some{p}} : R.State},
    exact: {out == R.State{front,back,Some{p}} : R.State}}

def Reject(-step: U32 -> Nat -> C.Words() -> C.Words() -> R.State -> Data,+deadline: Nat,+slack: Nat,+g: T.Geo,+cap: Nat) -> Type:
  @+r: U32 -> @+tail: Nat -> @+f: C.Words() -> @+b: C.Words() -> @+mid: R.State -> @+ff: C.Words() -> @+bb: C.Words() ->
  {U32.to_nat(r) == deadline : Nat} -> Radius.RoundLimits<g,r,tail,slack,cap> ->
  step(r,1n+Nat.add(tail,slack),f,b,mid) -> {mid == R.State{ff,bb,None{}} : R.State} -> Empty

def shifted(+r: U32,+k: Nat,+target: Nat,e: {Nat.add(U32.to_nat(r),1n+k) == target : Nat},size: {U32.to_nat(U32.add(r,1)) == 1n+U32.to_nat(r) : Nat}) ->
  {Nat.add(U32.to_nat(U32.add(r,1)),k) == target : Nat}:
  +n = U32.to_nat(r)
  %Equal.sym(Nat,U32.to_nat(U32.add(r,1)),1n+n,size) : {Nat.add(_,k) == target : Nat}
  %Equal.sym(Nat,1n+Nat.add(n,k),Nat.add(n,1n+k),Equal.sym(Nat,Nat.add(n,1n+k),1n+Nat.add(n,k),N.add_succ(n,k))) : {_ == target : Nat}
  e

def is_positive(n: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+_: True{}

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: k

def land(-step: U32 -> Nat -> C.Words() -> C.Words() -> R.State -> Data,+fuel: Nat,+tail: Nat,+remaining: Nat,+slack: Nat,+g: T.Geo,+cap: Nat,+r: U32,+f: C.Words(),+b: C.Words(),+out: R.State,+deadline: Nat,
  +mid: R.State,+ff: C.Words(),+bb: C.Words(),+p: T.Pt,at: {Nat.add(U32.to_nat(r),remaining) == deadline : Nat},eq: {1n+fuel == 1n+tail : Nat},
  room: Radius.RoundLimits<g,r,fuel,slack,cap>,evidence: step(r,1n+Nat.add(tail,slack),f,b,mid),hit: {mid == R.State{ff,bb,Some{p}} : R.State},exact: {out == R.State{ff,bb,Some{p}} : R.State}) ->
  Found<step,deadline,slack,g,cap,out>:
  +le : N.le(U32.to_nat(r),deadline) = (%at : N.le(U32.to_nat(r),_); N.le_add_right(U32.to_nat(r),remaining))
  +e = Equal.cong(Nat,Nat,pred,1n+fuel,1n+tail,eq)
  Found{r,tail,f,b,mid,le,(%e : Radius.RoundLimits<g,r,_,slack,cap>; room),evidence,ff,bb,p,hit,exact}

def Next(-step: U32 -> Nat -> C.Words() -> C.Words() -> R.State -> Data,+fuel: Nat,+slack: Nat,+g: T.Geo,+cap: Nat,+r: U32,+out: R.State,+deadline: Nat) -> Type:
  @remaining: Nat -> @+f: C.Words() -> @+b: C.Words() ->
  {Nat.add(U32.to_nat(r),remaining) == deadline : Nat} -> N.lt(remaining,fuel) ->
  Radius.Limits<g,r,fuel,slack,cap> -> Search.History<step,fuel,slack,r,f,b,out> ->
  Reject(step,deadline,slack,g,cap) -> Found<step,deadline,slack,g,cap,out>

def further(-step: U32 -> Nat -> C.Words() -> C.Words() -> R.State -> Data,+fuel: Nat,+tail: Nat,remaining: Nat,+slack: Nat,+g: T.Geo,+cap: Nat,+r: U32,+f: C.Words(),+b: C.Words(),+out: R.State,+deadline: Nat,
  +mid: R.State,+ff: C.Words(),+bb: C.Words(),at: {Nat.add(U32.to_nat(r),remaining) == deadline : Nat},eq: {1n+fuel == 1n+tail : Nat},fit: N.lt(remaining,1n+fuel),
  room: Radius.RoundLimits<g,r,fuel,slack,cap>,evidence: step(r,1n+Nat.add(tail,slack),f,b,mid),miss: {mid == R.State{ff,bb,None{}} : R.State},
  rest: Search.History<step,tail,slack,U32.add(r,1),ff,bb,out>,reject: Reject(step,deadline,slack,g,cap),
  recur: Next(step,fuel,slack,g,cap,U32.add(r,1),out,deadline)) ->
  Found<step,deadline,slack,g,cap,out>:
  match remaining:
    case 0n:
      +e = Equal.cong(Nat,Nat,pred,1n+fuel,1n+tail,eq)
      +here = Equal.trans(Nat,U32.to_nat(r),Nat.add(U32.to_nat(r),0n),deadline,Equal.sym(Nat,Nat.add(U32.to_nat(r),0n),U32.to_nat(r),N.add_zero(U32.to_nat(r))),at)
      Empty.absurd(Found<step,deadline,slack,g,cap,out>,reject(r,tail,f,b,mid,ff,bb,here,(%e : Radius.RoundLimits<g,r,_,slack,cap>; room),evidence,miss))
    case 1n+ +k:
      Radius.Bounds{_,_,_,size,next} = room
      +e = Equal.cong(Nat,Nat,pred,1n+fuel,1n+tail,eq)
      recur(k,ff,bb,shifted(r,k,deadline,at,size),fit,next,(%Equal.sym(Nat,fuel,tail,e) : Search.History<step,_,slack,U32.add(r,1),ff,bb,out>; rest),reject)

def select(-step: U32 -> Nat -> C.Words() -> C.Words() -> R.State -> Data,+fuel: Nat,+remaining: Nat,+slack: Nat,+g: T.Geo,+cap: Nat,+r: U32,+f: C.Words(),+b: C.Words(),+out: R.State,+deadline: Nat,
  at: {Nat.add(U32.to_nat(r),remaining) == deadline : Nat},fit: N.lt(remaining,1n+fuel),
  room: Radius.RoundLimits<g,r,fuel,slack,cap>,proof: Search.History<step,1n+fuel,slack,r,f,b,out>,reject: Reject(step,deadline,slack,g,cap),
  recur: Next(step,fuel,slack,g,cap,U32.add(r,1),out,deadline)) ->
  Found<step,deadline,slack,g,cap,out>:
  match proof:
    case Search.Spent{bad,_}: Empty.absurd(Found<step,deadline,slack,g,cap,out>,P.ft(Equal.cong(Nat,Bool,is_positive,0n,1n+fuel,Equal.sym(Nat,1n+fuel,0n,bad))))
    case Search.Landed{tail,eq,mid,evidence,ff,bb,p,hit,exact}:
      land(step,fuel,tail,remaining,slack,g,cap,r,f,b,out,deadline,mid,ff,bb,p,at,eq,room,evidence,hit,exact)
    case Search.Continued{tail,eq,mid,evidence,ff,bb,miss,rest}:
      further(step,fuel,tail,remaining,slack,g,cap,r,f,b,out,deadline,mid,ff,bb,at,eq,fit,room,evidence,miss,rest,reject,recur)

def first(-step: U32 -> Nat -> C.Words() -> C.Words() -> R.State -> Data,fuel: Nat,+remaining: Nat,+slack: Nat,+g: T.Geo,+cap: Nat,+r: U32,+f: C.Words(),+b: C.Words(),+out: R.State,+deadline: Nat,
  +pow: {cap == L.pow2(32n) : Nat},at: {Nat.add(U32.to_nat(r),remaining) == deadline : Nat},fit: N.lt(remaining,fuel),
  room: Radius.Limits<g,r,fuel,slack,cap>,proof: Search.History<step,fuel,slack,r,f,b,out>,reject: Reject(step,deadline,slack,g,cap)) ->
  Found<step,deadline,slack,g,cap,out>:
  match fuel:
    case 0n: Empty.absurd(Found<step,deadline,slack,g,cap,out>,N.lt_irrefl(0n)(N.lt_of_le_of_lt(0n,remaining,0n,N.zero_le(remaining),fit)))
    case 1n+ +fuel0:
      select(step,fuel0,remaining,slack,g,cap,r,f,b,out,deadline,at,fit,Radius.step(g,r,fuel0,slack,cap,pow,room),proof,reject,
        k => +ff => +bb => at0 => fit0 => room0 => history0 => reject0 =>
          first(step,fuel0,k,slack,g,cap,U32.add(r,1),ff,bb,out,deadline,pow,at0,fit0,room0,history0,reject0))
