import Base
import ./div-estimate-proof.bend as E
import ./div-window-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def le.both(+q: Nat,+v: Nat,+cap: Nat,h: N.le(q,v),hc: N.le(q,cap)) -> N.le(q,Nat.min(v,cap)):
  match q v cap:
    case 0n a b: N.zero_le(Nat.min(a,b))
    case 1n+j 0n b: h
    case 1n+j 1n+a 0n: hc
    case 1n+ +j 1n+ +a 1n+ +b:
      le.both(j,a,b,N.le_of_succ_le_succ(j,a,h),N.le_of_succ_le_succ(j,b,hc))

def le.left(+v: Nat,+cap: Nat) -> N.le(Nat.min(v,cap),v):
  match v cap:
    case 0n b: {==}
    case 1n+a 0n: {==}
    case 1n+a 1n+b: le.left(a,b)

def le.right(+v: Nat,+cap: Nat) -> N.le(Nat.min(v,cap),cap):
  match v cap:
    case 0n b: N.zero_le(b)
    case 1n+a 0n: {==}
    case 1n+a 1n+b: le.right(a,b)

type Budget<-q: Nat,-d: Nat,-cap: Nat> is Data:
  Budget{lower: N.le(q,d), upper: N.le(d,2n+q), bound: N.le(d,cap)}

def estimate(+q: Nat,+u: Nat,+x: Nat,+v: Nat,+p: Nat,+lo: Nat,+cap: Nat,
  pv: N.lt(0n,v),pp: N.lt(0n,p),half: N.le(1n+q,Nat.mul(2n,v)),low: N.lt(lo,p),room: N.le(q,cap),
  exact: W.Quotient<Nat.add(Nat.mul(v,p),lo),x,q>,prefix: W.Quotient<p,x,u>) -> Budget<q,Nat.min(Nat.div(u,v),cap),cap>:
  W.Quotient{qlo,qhi} = exact
  W.Quotient{ulo,uhi} = prefix
  +est = Nat.div(u,v)
  +d = Nat.min(est,cap)
  +lower = E.lower(q,u,x,v,p,lo,pv,pp,qlo,uhi)
  +upper = N.le_of_lt_succ(est,2n+q,E.upper(q,u,x,v,p,lo,half,low,ulo,qhi))
  Budget{le.both(q,est,cap,lower,room),N.le_trans(d,est,2n+q,le.left(est,cap),upper),le.right(est,cap)}
