import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-split-proof.bend as Split
import ./order-proof.bend as Order
import ./mul-kara-proof.bend as K
import ./div-at-proof.bend as At
import ./div-top-proof.bend as Top
import ./div-window-proof.bend as W
import ./div-prefix-proof.bend as Prefix
import ./div-word-estimate-proof.bend as WordProof
import ./div-clamp-proof.bend as Clamp
import bend-mathlib@0.8.0.0/nat.bend as N

def digit(+k: Nat,+xs: M.Limbs,+vt: U32) -> U32:
  U32.min(U32.div(U32.add(U32.mul(B.Mag.at(xs,1n+k),10000),B.Mag.at(xs,k)),vt),9999)

def divisor.bound(+r: Nat,+p: Nat,+b: Nat,+v: Nat,+lo: Nat,e: {b == Nat.add(Nat.mul(v,p),lo) : Nat},
  lv: N.lt(v,r),ll: N.lt(lo,p)) -> N.lt(b,Nat.mul(r,p)):
  +w = Nat.mul(p,v)
  +t = Nat.mul(p,r)
  +s = Nat.add(lo,w)
  +bound = Order.lift_lt(p,lo,0n,v,r,ll,lv)
  %Equal.sym(Nat,b,Nat.add(Nat.mul(v,p),lo),e) : N.lt(_,Nat.mul(r,p))
  %Equal.sym(Nat,Nat.add(Nat.mul(v,p),lo),s,Equal.trans(Nat,Nat.add(Nat.mul(v,p),lo),Nat.add(w,lo),s,
    Equal.cong(Nat,Nat,n => Nat.add(n,lo),Nat.mul(v,p),w,N.mul_comm(v,p)),N.add_comm(w,lo))) : N.lt(_,Nat.mul(r,p))
  %N.mul_comm(p,r) : N.lt(s,_)
  %N.zero_add(t) : N.lt(s,_)
  bound

def window.cast(+a: Nat,+b: Nat,+x: Nat,+q: Nat,e: {a == b : Nat},h: W.Quotient<a,x,q>) -> W.Quotient<b,x,q>:
  %e : W.Quotient<_,x,q>
  h

def budget.cast(+q: Nat,+a: Nat,+b: Nat,+lim: Nat,e: {a == b : Nat},h: Clamp.Budget<q,a,lim>) -> Clamp.Budget<q,b,lim>:
  %e : Clamp.Budget<q,_,lim>
  h

def limit.bound(+n: Nat,+r: Nat,+li: Nat,er: {r == 1n+li : Nat},en: N.le(n,li)) -> N.lt(n,r):
  %Equal.sym(Nat,r,1n+li,er) : N.lt(n,_)
  N.lt_of_le_of_lt(n,li,1n+li,en,N.lt_succ_self(li))

def known(+r: Nat,+cap: Nat,+limit: Nat,env: K.Settings<r,cap>,+k: Nat,+bn: M.Limbs,+xs: M.Limbs,
  ea: {B.Mag.len(bn) == 1n+k : Nat},el: {U32.to_nat(9999) == limit : Nat},+er: {r == 1n+limit : Nat},
  +dr: N.lt(0n,r),+dv: N.lt(0n,U32.to_nat(B.Mag.top(bn))),dt: N.lt(U32.to_nat(B.Mag.top(bn)),r),
  half: N.le(r,Nat.mul(2n,U32.to_nat(B.Mag.top(bn)))),db: M.digits(10000,bn),+ds: M.digits(10000,xs),
  +bp: N.lt(0n,M.value(r,bn)),+lim: N.lt(M.value(r,xs),Nat.mul(r,M.value(r,bn)))) ->
  Clamp.Budget<Nat.div(M.value(r,xs),M.value(r,bn)),U32.to_nat(digit(k,xs,B.Mag.top(bn))),limit>:
  K.Settings{+eb,ec,_,fit,+pos,_} = env
  +b = M.value(r,bn)
  +x = M.value(r,xs)
  +vt = B.Mag.top(bn)
  +v = U32.to_nat(vt)
  +p = Split.place(r,k)
  +lo = M.value(r,List.take(&2,U32,bn,k))
  +q = Nat.div(x,b)
  +u = M.value(r,List.drop(&2,U32,xs,k))
  +num = U32.add(U32.mul(B.Mag.at(xs,1n+k),10000),B.Mag.at(xs,k))
  +d = U32.to_nat(digit(k,xs,vt))
  +dlim = Nat.min(Nat.div(u,v),limit)
  +blt = Prefix.take.bound(10000,r,k,bn,eb,dr,db)
  +divisor = Top.factor(r,k,bn,ea)
  +bb = divisor.bound(r,p,b,v,lo,divisor,dt,blt)
  +xb = N.lt_of_lt_of_le(x,Nat.mul(r,b),Nat.mul(r,Nat.mul(r,p)),lim,N.mul_le_mul_left(b,Nat.mul(r,p),r,N.le_of_lt(b,Nat.mul(r,p),bb)))
  +read = At.two(r,k,xs,At.drop.bound(10000,r,1n+k,xs,eb,dr,ds,xb))
  +hi = B.Mag.at(xs,1n+k)
  +low = B.Mag.at(xs,k)
  +lo2 = U32.to_nat(low)
  +hi2 = U32.to_nat(hi)
  +pair = WordProof.pair(10000,hi,low,r,cap,eb,ec,fit,
    Order.digit(10000,r,hi,eb,WordProof.at.digit(10000,1n+k,xs,pos,ds)),
    Order.digit(10000,r,low,eb,WordProof.at.digit(10000,k,xs,pos,ds)))
  +num_eq = Equal.trans(Nat,U32.to_nat(num),Nat.add(lo2,Nat.mul(r,hi2)),u,pair,Equal.sym(Nat,u,Nat.add(lo2,Nat.mul(r,hi2)),read))
  +raw = WordProof.estimate(num,vt,9999,u,v,limit,num_eq,{==},el,dv)
  +qd = W.div.bound(b,x,r,lim)
  +qroom : N.le(q,limit) = N.le_of_lt_succ(q,limit,(%er : N.lt(q,_); qd))
  +halfq = N.le_trans(1n+q,r,Nat.mul(2n,v),N.succ_le_of_lt(q,r,qd),half)
  +exact = window.cast(b,Nat.add(Nat.mul(v,p),lo),x,q,divisor,W.from.div(b,x,bp))
  +budget = Clamp.estimate(q,u,x,v,p,lo,limit,dv,Prefix.positive(r,k,dr),halfq,blt,qroom,exact,Prefix.prefix(10000,r,k,xs,eb,dr,ds))
  budget.cast(q,dlim,d,limit,Equal.sym(Nat,d,dlim,raw),budget)
