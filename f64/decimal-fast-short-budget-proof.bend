import Base
import ./f64.bend as F
import ./decimal-fast-short-trace-proof.bend as Trace
import ./decimal-fast-digits-proof.bend as Digits
import ./decimal-fast-div10-proof.bend as D
import ./decimal-nearest-proof.bend as W
import ./decimal-add-proof.bend as Add
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-retained-proof.bend as Scale
import ./decimal-positive-cut-proof.bend as Power
import ./trunc-proof.bend as Trunc
import bend-mathlib@0.8.0.0/nat.bend as N

def center(s: Trace.State) -> F.W2:
  match s:
    case Trace.Cursor{_,_,w,_,_,_,_}: w

def digit_bound(+cap: Nat,+old: F.W2,+q: F.W2,+digit: U32,+b: Nat,proof: D.Exact(cap,old,(q,digit)),
    fit: N.lt(W.rank(cap,old),Nat.pow(10n,1n+b))) -> N.lt(W.rank(cap,q),Nat.pow(10n,b)):
  (split,_) = proof
  Digits.quotient_fit(W.rank(cap,old),W.rank(cap,q),U32.to_nat(digit),Nat.pow(10n,b),split,fit)

def center_step_at(s: Trace.State,+t: Trace.State,+b: Nat,+cap: Nat,+half: Nat,+l: F.W2,+lr: U32,+h: F.W2,+hr: U32,+q: F.W2,+digit: U32,
    valid: Trace.Valid(s,t,l,lr,h,hr,q,digit),radix: Add.Radix<half,cap>,ten: N.le(10n,half),fit: N.lt(W.rank(cap,center(s)),Nat.pow(10n,1n+b))) ->
    N.lt(W.rank(cap,center(t)),Nat.pow(10n,b)):
  match s:
    case Trace.Cursor{_,_,+x,+ix,+near,_,+tail}:
      (_,_,rank,_,next) = valid
      +j = F.Fast.inc(Bool.not(U32.is_zero(lr)),l)
      +up = Trace.advance(j,h,q,digit,ix,near,tail)
      %next : N.lt(W.rank(cap,center(_)),Nat.pow(10n,b))
      digit_bound(cap,x,q,digit,b,D.exact_on(cap,x,(q,digit),rank,D.exact(half,cap,x,radix,ten)),fit)

def center_step(+s: Trace.State,+t: Trace.State,+b: Nat,+cap: Nat,+half: Nat,m: Trace.Move<s,t>,radix: Add.Radix<half,cap>,ten: N.le(10n,half),
    fit: N.lt(W.rank(cap,center(s)),Nat.pow(10n,1n+b))) -> N.lt(W.rank(cap,center(t)),Nat.pow(10n,b)):
  Trace.Step{l,lr,h,hr,q,digit,valid} = m
  center_step_at(s,t,b,cap,half,l,lr,h,hr,q,digit,valid,radix,ten,fit)

type Budget<-cap: Nat,-finish: Trace.State,-steps: Nat,-original: Nat> is Type:
  Budget{left: Nat,balance: {Nat.add(left,steps) == original : Nat},fit: N.lt(W.rank(cap,center(finish)),Nat.pow(10n,left))}

def spend(+cap: Nat,+finish: Trace.State,+count: Nat,+rest: Nat,+b: Nat,e: {count == 1n+rest : Nat},result: Budget<cap,finish,rest,b>) -> Budget<cap,finish,count,1n+b>:
  Budget{+left,sum,fit} = result
  +join = Equal.trans(Nat,Nat.add(left,count),Nat.add(left,1n+rest),1n+b,Equal.cong(Nat,Nat,j => Nat.add(left,j),count,1n+rest,e),
    Equal.trans(Nat,Nat.add(left,1n+rest),1n+Nat.add(left,rest),1n+b,N.add_succ(left,rest),
      Equal.cong(Nat,Nat,j => 1n+j,Nat.add(left,rest),b,sum)))
  Budget{left,join,fit}

def path(fuel: Nat,b: Nat,+s: Trace.State,+t: Trace.State,+count: Nat,+cap: Nat,+half: Nat,p: Trace.Path<s,t,count>,
    fit: N.le(count,fuel),room: N.le(fuel,b),bound: N.lt(W.rank(cap,center(s)),Nat.pow(10n,b)),+radix: Add.Radix<half,cap>,+ten: N.le(10n,half)) ->
    Budget<cap,t,count,b>:
  match fuel b p:
    case _ +b0 Trace.ShortStop{same,zero}:
      +sum = Equal.trans(Nat,Nat.add(b0,count),Nat.add(b0,0n),b0,Equal.cong(Nat,Nat,j => Nat.add(b0,j),count,0n,zero),N.add_zero(b0))
      Budget{b0,sum,(%same : N.lt(W.rank(cap,center(_)),Nat.pow(10n,b0)); bound)}
    case 0n +b0 Trace.ShortMore{_,+rest,e,_,_}:
      Empty.absurd(Budget<cap,t,count,b0>,Trunc.false_true(Cell.le_left_at(1n+rest,count,0n,Equal.sym(Nat,count,1n+rest,e),fit)))
    case 1n+f 0n Trace.ShortMore{_,_,_,_,_}:
      Empty.absurd(Budget<cap,t,count,0n>,Trunc.false_true(room))
    case 1n+ +f 1n+ +b0 Trace.ShortMore{+next,+rest,+e,edge,cont}:
      +r = N.le_of_succ_le_succ(rest,f,Cell.le_left_at(1n+rest,count,1n+f,Equal.sym(Nat,count,1n+rest,e),fit))
      spend(cap,t,count,rest,b0,e,path(f,b0,next,t,rest,cap,half,cont,r,N.le_of_succ_le_succ(f,b0,room),center_step(s,next,b0,cap,half,edge,radix,ten,bound),radix,ten))

def carry_room(+x: Nat,+b: Nat,fit: N.lt(x,Nat.pow(10n,b))) -> N.lt(1n+x,Nat.pow(10n,1n+b)):
  +g = Nat.pow(10n,b)
  +m = Nat.mul(1n,g)
  +p = Nat.mul(10n,g)
  +more = D.lt_at(g,m,p,Equal.sym(Nat,m,g,N.one_mul(g)),Scale.scale_strict(1n,10n,g,Power.power_pos(b,10n,{==}),{==}))
  N.lt_of_le_of_lt(1n+x,g,p,N.succ_le_of_lt(x,g,fit),more)
