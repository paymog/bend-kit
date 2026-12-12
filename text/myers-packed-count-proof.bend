import Base
import ./text.bend as T
import ./myers-coordinate-proof.bend as K
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-proof.bend as F
import ./myers-reach-proof.bend as R
import ./myers-reach-limit-proof.bend as Limit
import ./myers-row-diagonal-proof.bend as Diag
import ./myers-snake-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def no_less(+x: U32,+y: U32,le: N.le(U32.to_nat(y),U32.to_nat(x))) -> {U32.is_lt(x,y) == False{} : Bool}:
  Equal.trans(Bool,U32.is_lt(x,y),Nat.is_lt(U32.to_nat(x),U32.to_nat(y)),False{},
    L.u32_is_lt_nat(x,y),N.not_lt_of_le(U32.to_nat(y),U32.to_nat(x),le))

def stop(~A: Data,~eq: A -> A -> Bool,~ax: U32 -> A,~bx: U32 -> A,+rev: Bool,+g: T.Geo,+d: Nat,+i: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  +fit: N.lt(Nat.add(d,U32.to_nat(T.geo.n(g))),cap)) -> {D.hit(~A,~eq,~ax,~bx,rev,g,Unit{},d,i,U32.to_nat(T.geo.n(g))) == False{} : Bool}:
  +n = T.geo.n(g)
  +f = U32.to_nat(n)
  +dw = U32.from_nat(d)
  +x = K.axis(dw,f)
  +y = K.axis(U32.from_nat(i),f)
  +word = Diag.width(d,cap,pow,N.lt_of_le_of_lt(d,Nat.add(d,f),cap,N.le_add_right(d,f),fit))
  +sum = K.axis_value(dw,f,d,cap,word,pow,fit)
  +bound : N.le(f,U32.to_nat(x)) = (%Equal.sym(Nat,U32.to_nat(x),Nat.add(d,f),sum) : N.le(f,_); N.le_add_left(f,d))
  %Equal.sym(Bool,U32.is_lt(x,n),False{},no_less(x,n,bound)) :
    {S.hit(~A,~eq,Bool.and(_,U32.is_lt(y,T.geo.m(g))),ax,bx,rev,g,x,y) == False{} : Bool}
  {==}

def reach_case(~E: Data,~probe: E -> Nat -> Bool,+env: E,+cap: Nat,fuel: Nat,more: Bool,+s: Nat,+le: N.le(s,cap),
  e: {Nat.is_lt(s,cap) == more : Bool},+stop_at: {probe(env,cap) == False{} : Bool}) -> N.le(R.reach(~E,~probe,env,fuel,s),cap):
  match fuel more:
    case 0n _: le
    case 1n+ +f False{}:
      +at = N.le_antisymm(s,cap,le,N.le_of_not_lt(s,cap,e))
      +stopped : {probe(env,s) == False{} : Bool} = (%Equal.sym(Nat,s,cap,at) : {probe(env,_) == False{} : Bool}; stop_at)
      %Equal.sym(Nat,R.reach(~E,~probe,env,1n+f,s),s,Limit.stopped(~E,~probe,env,f,s,stopped)) : N.le(_,cap)
      le
    case 1n+ +f True{}:
      R.cases_next(probe(env,s),s,R.reach(~E,~probe,env,f,1n+s),cap,le,
        reach_case(~E,~probe,env,cap,f,Nat.is_lt(1n+s,cap),1n+s,N.succ_le_of_lt(s,cap,e),{==},stop_at))

def smaller(+d: Nat,+f: Nat,+cap: Nat,h: N.lt(Nat.add(1n+d,f),cap)) -> N.lt(Nat.add(d,f),cap):
  +n = Nat.add(d,f)
  N.lt_of_lt_of_le(n,1n+n,cap,N.lt_succ_self(n),N.le_of_lt(1n+n,cap,h))

def extend(~A: Data,~eq: A -> A -> Bool,~ax: U32 -> A,~bx: U32 -> A,+rev: Bool,+g: T.Geo,+d: Nat,+i: Nat,+s: Nat,+cap: Nat,
  +pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(d,U32.to_nat(T.geo.n(g))),cap),le: N.le(s,U32.to_nat(T.geo.n(g)))) ->
  N.le(R.reach(~F.At<Unit>,~F.at(~Unit,~D.hit(~A,~eq,~ax,~bx,rev,g)),F.At{Unit{},d,i},U32.to_nat(T.geo.n(g)),s),U32.to_nat(T.geo.n(g))):
  +f = U32.to_nat(T.geo.n(g))
  reach_case(~F.At<Unit>,~F.at(~Unit,~D.hit(~A,~eq,~ax,~bx,rev,g)),F.At{Unit{},d,i},f,f,Nat.is_lt(s,f),s,le,{==},stop(~A,~eq,~ax,~bx,rev,g,d,i,cap,pow,fit))

def best(~A: Data,~eq: A -> A -> Bool,~ax: U32 -> A,~bx: U32 -> A,+rev: Bool,+g: T.Geo,d: Nat,i: Nat,+cap: Nat,
  +pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(d,U32.to_nat(T.geo.n(g))),cap)) ->
  N.le(F.best(~Unit,~D.hit(~A,~eq,~ax,~bx,rev,g),Unit{},U32.to_nat(T.geo.n(g)),d,i),U32.to_nat(T.geo.n(g))):
  match d i:
    case 0n 0n: extend(~A,~eq,~ax,~bx,rev,g,0n,0n,0n,cap,pow,fit,N.zero_le(U32.to_nat(T.geo.n(g))))
    case 1n+ +j 0n:
      +f = U32.to_nat(T.geo.n(g))
      extend(~A,~eq,~ax,~bx,rev,g,1n+j,0n,F.best(~Unit,~D.hit(~A,~eq,~ax,~bx,rev,g),Unit{},f,j,0n),cap,pow,fit,
        best(~A,~eq,~ax,~bx,rev,g,j,0n,cap,pow,smaller(j,f,cap,fit)))
    case 0n 1n+ +j:
      +f = U32.to_nat(T.geo.n(g))
      extend(~A,~eq,~ax,~bx,rev,g,0n,1n+j,F.best(~Unit,~D.hit(~A,~eq,~ax,~bx,rev,g),Unit{},f,0n,j),cap,pow,fit,
        best(~A,~eq,~ax,~bx,rev,g,0n,j,cap,pow,fit))
    case 1n+ +j 1n+ +k:
      +f = U32.to_nat(T.geo.n(g))
      +l = F.best(~Unit,~D.hit(~A,~eq,~ax,~bx,rev,g),Unit{},f,j,1n+k)
      +r = F.best(~Unit,~D.hit(~A,~eq,~ax,~bx,rev,g),Unit{},f,1n+j,k)
      extend(~A,~eq,~ax,~bx,rev,g,1n+j,1n+k,Nat.max(l,r),cap,pow,fit,
        F.max_bound(l,r,f,best(~A,~eq,~ax,~bx,rev,g,j,1n+k,cap,pow,smaller(j,f,cap,fit)),best(~A,~eq,~ax,~bx,rev,g,1n+j,k,cap,pow,fit)))
