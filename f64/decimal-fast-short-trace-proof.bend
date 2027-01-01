import Base
import ./f64.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N

type State is Data:
  Cursor{low: F.W2,high: F.W2,center: F.W2,index: U32,near: Bool,round: Bool,tail: Bool}

def picked(state: State) -> F.W2:
  match state:
    case Cursor{_,_,c,_,_,round,_}: F.Fast.inc(round,c)

def cursor(state: State) -> U32:
  match state:
    case Cursor{_,_,_,index,_,_,_}: index

def render(+state: State) -> String: F.Fast.format(picked(state),cursor(state))

def run(f: Nat,state: State) -> String:
  match state:
    case Cursor{lo,hi,+c,ix,near,up,tail}: F.Fast.short(f,F.Fast.div10(lo),F.Fast.div10(hi),F.Fast.div10(c),c,ix,near,up,tail)

def advance(+lo: F.W2,+hi: F.W2,+center: F.W2,+digit: U32,+ix: U32,+near: Bool,+tail: Bool) -> State:
  Cursor{lo,hi,center,U32.sub(ix,1),near,
    F.Fast.round.in(near,lo,hi,center,Bool.or(U32.is_gt(digit,5),Bool.and(U32.is_eq(digit,5),Bool.or(tail,F.Fast.odd(center))))),
    Bool.or(tail,Bool.not(U32.is_zero(digit)))}

def Valid(start: State,+next: State,+lo: F.W2,+lr: U32,+hi: F.W2,+hr: U32,+c: F.W2,+digit: U32) -> Type:
  match start:
    case Cursor{l,h,v,ix,near,_,tail}:
      {F.Fast.div10(l) == (lo,lr) : F.W2 & U32} &
      {F.Fast.div10(h) == (hi,hr) : F.W2 & U32} &
      {F.Fast.div10(v) == (c,digit) : F.W2 & U32} &
      {F.W2.ge(hi,F.Fast.inc(Bool.not(U32.is_zero(lr)),lo)) == True{} : Bool} &
      {advance(F.Fast.inc(Bool.not(U32.is_zero(lr)),lo),hi,c,digit,ix,near,tail) == next : State}

type Move<-start: State,-next: State> is Type:
  Step{lo: F.W2,lr: U32,hi: F.W2,hr: U32,c: F.W2,digit: U32,
    valid: Valid(start,next,lo,lr,hi,hr,c,digit)}

type Path<-start: State,-finish: State,-count: Nat> is Type:
  ShortStop{same: {start == finish : State},count_zero: {count == 0n : Nat}}
  ShortMore{next: State,rest: Nat,consumed: {count == 1n+rest : Nat},transition: Move<start,next>,path: Path<next,finish,rest>}

type Ran<-fuel: Nat,-start: State,-out: String> is Type:
  Ran{finish: State,steps: Nat,fit: N.le(steps,fuel),path: Path<start,finish,steps>,text: {out == render(finish) : String}}

def extend(+fuel: Nat,+start: State,+next: State,+out: String,step: Move<start,next>,r: Ran<fuel,next,out>) -> Ran<1n+fuel,start,out>:
  Ran{finish,+n,w,path,text} = r
  Ran{finish,1n+n,N.succ_le_succ(n,fuel,w),ShortMore{next,n,{==},step,path},text}

def decide(go: Bool,+fuel: Nat,+start: State,+next: State,+accept: String,+reject: String,
    skip: {reject == render(start) : String},take: {go == True{} : Bool} -> Move<start,next>,
    rec: {go == True{} : Bool} -> Ran<fuel,next,accept>) ->
    Ran<1n+fuel,start,F.Txt.if(String,go,u => accept,u => reject)>:
  match go:
    case True{}: extend(fuel,start,next,accept,take({==}),rec({==}))
    case False{}: Ran{start,0n,N.zero_le(1n+fuel),ShortStop{{==},{==}},skip}

def unpack(+fuel: Nat,+l: F.W2,+h: F.W2,+cc: F.W2,+ix: U32,+near: Bool,+round: Bool,+tail: Bool,
    lo: F.W2 & U32,hi: F.W2 & U32,c: F.W2 & U32,
    l_split: {F.Fast.div10(l) == lo : F.W2 & U32},h_split: {F.Fast.div10(h) == hi : F.W2 & U32},c_split: {F.Fast.div10(cc) == c : F.W2 & U32},
    rec: @+s: State -> Ran<fuel,s,run(fuel,s)>) ->
    Ran<1n+fuel,Cursor{l,h,cc,ix,near,round,tail},F.Fast.short(1n+fuel,lo,hi,c,cc,ix,near,round,tail)>:
  (+a,+lr) = lo
  (+b,+hr) = hi
  (+q,+d) = c
  +j = F.Fast.inc(Bool.not(U32.is_zero(lr)),a)
  +s : State = Cursor{l,h,cc,ix,near,round,tail}
  +next = advance(j,b,q,d,ix,near,tail)
  decide(F.W2.ge(b,j),fuel,s,next,run(fuel,next),render(s),{==},
    flag => Step{a,lr,b,hr,q,d,(l_split,h_split,c_split,flag,{==})},ok => rec(next))

def go(fuel: Nat,state: State) -> Ran<fuel,state,run(fuel,state)>:
  match fuel state:
    case 0n Cursor{+l,+h,+c,+ix,+n,+r,+t}: Ran{Cursor{l,h,c,ix,n,r,t},0n,{==},ShortStop{{==},{==}},{==}}
    case 1n+ +f Cursor{+l,+h,+c,+ix,+n,+r,+t}:
      unpack(f,l,h,c,ix,n,r,t,F.Fast.div10(l),F.Fast.div10(h),F.Fast.div10(c),{==},{==},{==},+s => go(f,s))
