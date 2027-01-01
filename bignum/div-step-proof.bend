import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-limb-proof.bend as P
import ./mul-kara-proof.bend as K
import ./norm-top-proof.bend as T
import ./digit-proof.bend as D
import ./order-proof.bend as Order
import ./div-window-proof.bend as W
import ./div-clamp-proof.bend as Clamp
import ./div-estimator-bridge-proof.bend as E
import ./div-scale-proof.bend as Scale
import ./div-fix-proof.bend as F
import ./div-settle-proof.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def trial.product(+r: Nat,+p: M.Limbs,+b: Nat,+d: Nat,e: P.Eval<r,p,Nat.mul(b,d)>) -> P.Eval<r,p,Nat.mul(d,b)>:
  %N.mul_comm(b,d) : P.Eval<r,p,_>
  e

def correct(+r: Nat,+cap: Nat,+limit: Nat,+env: K.Settings<r,cap>,+k: Nat,+bn: M.Limbs,+xs: M.Limbs,+qs: M.Limbs,
  +dr: N.lt(0n,r),er: {r == 1n+limit : Nat},+db: M.digits(10000,bn),ds: M.digits(10000,xs),tb: M.top.ok(bn),+ts: M.top.ok(xs),
  window: W.Quotient<M.value(r,bn),M.value(r,xs),Nat.div(M.value(r,xs),M.value(r,bn))>,
  budget: Clamp.Budget<Nat.div(M.value(r,xs),M.value(r,bn)),U32.to_nat(E.digit(k,xs,B.Mag.top(bn))),limit>) ->
  S.Settled<r,M.value(r,xs),M.value(r,bn),Nat.div(M.value(r,xs),M.value(r,bn)),qs,B.Mag.fix(3n,E.digit(k,xs,B.Mag.top(bn)),B.Mag.scale(bn,E.digit(k,xs,B.Mag.top(bn))),xs,bn,qs)>:
  Clamp.Budget{low,upper,dl} = budget
  +b = M.value(r,bn)
  +x = M.value(r,xs)
  +q = Nat.div(x,b)
  +w = E.digit(k,xs,B.Mag.top(bn))
  +d = U32.to_nat(w)
  +p = B.Mag.scale(bn,w)
  +cmp = B.Mag.cmp(p,xs)
  +bound = E.limit.bound(d,r,limit,er,dl)
  +hp : P.Eval<r,p,Nat.mul(d,b)> = trial.product(r,p,b,d,Scale.value(r,cap,env,bn,w,dr,bound,db))
  +hx : P.Eval<r,xs,x> = P.Eval{ds,{==}}
  +ord = F.compare(r,cap,env,p,xs,Nat.mul(d,b),x,hp,hx,Scale.top(r,cap,env,bn,w,dr,bound,db,tb),ts)
  F.fix(3n,cmp,d,r,cap,env,b,x,q,w,p,xs,bn,qs,hp,hx,P.Eval{db,{==}},ts,{==},{==},ord,window,low,
    N.le_trans(d,2n+q,3n+q,upper,N.le_of_lt(2n+q,3n+q,N.lt_succ_self(2n+q))))

def brought.bound(+r: Nat,+x: U32,+xs: M.Limbs,+b: Nat,dx: N.lt(U32.to_nat(x),r),hs: N.lt(M.value(r,xs),b)) ->
  N.lt(M.value(r,B.Mag.cons(x,xs)),Nat.mul(r,b)):
  +a = U32.to_nat(x)
  +s = M.value(r,xs)
  +v = Nat.add(a,Nat.mul(r,s))
  +p = Nat.mul(r,b)
  %Equal.sym(Nat,M.value(r,B.Mag.cons(x,xs)),v,M.cons(r,x,xs)) : N.lt(_,p)
  %Equal.sym(Nat,Nat.add(0n,p),p,N.zero_add(p)) : N.lt(v,_)
  Order.lift_lt(r,a,0n,s,b,dx,hs)

type Divisor<-r: Nat,-k: Nat,-bn: M.Limbs> is Data:
  Divisor{length: {B.Mag.len(bn) == 1n+k : Nat}, digits: M.digits(10000,bn), normal: M.top.ok(bn),
    pos: N.lt(0n,M.value(r,bn)), top_nonzero: N.lt(0n,U32.to_nat(B.Mag.top(bn))),
    top_digit: N.lt(U32.to_nat(B.Mag.top(bn)),r), top_half: N.le(r,Nat.mul(2n,U32.to_nat(B.Mag.top(bn))))}

def radix(+r: Nat,+cap: Nat,env: K.Settings<r,cap>) -> {U32.to_nat(10000) == r : Nat}:
  K.Settings{e,_,_,_,_,_} = env
  e

def window(+xs: M.Limbs,+k: Nat) ->
  {U32.add(U32.mul(B.Mag.at(xs,1n+k),10000),B.Mag.at(xs,k)) == B.Mag.window(xs,1n+k,k) : U32}:
  match xs k:
    case Nil{} _: {==}
    case x <> t 0n: {==}
    case x <> t 1n+j: window(t,j)

def step(+r: Nat,+cap: Nat,+limit: Nat,+env: K.Settings<r,cap>,el: {U32.to_nat(9999) == limit : Nat},+er: {r == 1n+limit : Nat},
  +dr: N.lt(0n,r),+k: Nat,+bn: M.Limbs,divisor: Divisor<r,k,bn>,+x: U32,+qs: M.Limbs,+xs: M.Limbs,
  +dx: N.lt(U32.to_nat(x),U32.to_nat(10000)),ds: M.digits(10000,xs),ts: M.top.ok(xs),hs: N.lt(M.value(r,xs),M.value(r,bn))) ->
  S.Settled<r,M.value(r,B.Mag.cons(x,xs)),M.value(r,bn),Nat.div(M.value(r,B.Mag.cons(x,xs)),M.value(r,bn)),qs,
    B.Mag.step(x,bn,1n+k,k,B.Mag.top(bn),(qs,xs))>:
  Divisor{ea,+db,tb,+bp,dv,dt,half} = divisor
  +row = B.Mag.cons(x,xs)
  +v = M.value(r,row)
  +b = M.value(r,bn)
  +digits = D.cons(10000,x,xs,dx,ds)
  +bound = brought.bound(r,x,xs,b,Order.digit(10000,r,x,radix(r,cap,env),dx),hs)
  +vt = B.Mag.top(bn)
  %window(row,k) : S.Settled<r,v,b,Nat.div(v,b),qs,
    B.Mag.fix(3n,U32.min(U32.div(_,vt),9999),B.Mag.scale(bn,U32.min(U32.div(_,vt),9999)),row,bn,qs)>
  correct(r,cap,limit,env,k,bn,row,qs,dr,er,db,digits,tb,T.cons(x,xs,ts),W.from.div(b,v,bp),
    E.known(r,cap,limit,env,k,bn,row,ea,el,er,dr,dv,dt,half,db,digits,bp,bound))
