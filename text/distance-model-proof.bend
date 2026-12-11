import Base
import ./text.bend as T
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/u32.bend as W

def cost(equal: Bool) -> Nat:
  match equal:
    case True{}: 0n
    case False{}: 1n

def charge(equal: Bool) -> {U32.to_nat(Bool.pick(U32,equal,0,1)) == cost(equal) : Nat}:
  match equal:
    case True{}: {==}
    case False{}: {==}

def cell(+u: Nat,+l: Nat,+d: Nat,+same: Bool) -> Nat:
  Nat.min(Nat.min(1n+u,1n+l),Nat.add(d,cost(same)))

def word_cell(+u: U32,+l: U32,+d: U32,+same: Bool) -> U32:
  U32.min(U32.min((u + 1 : U32),(l + 1 : U32)),(d + Bool.pick(U32,same,0,1) : U32))

def exact_inc(+u: U32,h: N.lt(1n+U32.to_nat(u),L.pow2(32n))) -> {U32.to_nat((u + 1 : U32)) == 1n+U32.to_nat(u) : Nat}:
  +z = U32.inc(u)
  +a = (u + 1 : U32)
  Equal.trans(Nat,U32.to_nat(a),U32.to_nat(z),1n+U32.to_nat(u),
    Equal.cong(U32,Nat,U32.to_nat,a,z,L.u32_add_one(u)),L.u32_inc_nat(u,h))

def min_cong(+a: Nat,+b: Nat,+c: Nat,+d: Nat,ea: {a == c : Nat},eb: {b == d : Nat}) -> {Nat.min(a,b) == Nat.min(c,d) : Nat}:
  %ea : {Nat.min(a,b) == Nat.min(_,d) : Nat}
  %eb : {Nat.min(a,b) == Nat.min(a,_) : Nat}
  {==}

def min_bridge(+a: U32,+b: U32,+x: Nat,+y: Nat,ea: {U32.to_nat(a) == x : Nat},eb: {U32.to_nat(b) == y : Nat}) -> {U32.to_nat(U32.min(a,b)) == Nat.min(x,y) : Nat}:
  +p = U32.to_nat(a)
  +q = U32.to_nat(b)
  Equal.trans(Nat,U32.to_nat(U32.min(a,b)),Nat.min(p,q),Nat.min(x,y),W.u32_min_to_nat(a,b),min_cong(p,q,x,y,ea,eb))

def charged(+d: U32,+s: U32,+k: Nat,e: {U32.to_nat(s) == k : Nat},fit: N.lt(Nat.add(U32.to_nat(d),k),L.pow2(32n))) ->
  {U32.to_nat((d + s : U32)) == Nat.add(U32.to_nat(d),k) : Nat}:
  +left = Nat.add(U32.to_nat(d),U32.to_nat(s))
  +right = Nat.add(U32.to_nat(d),k)
  +p = Equal.cong(Nat,Nat,x => Nat.add(U32.to_nat(d),x),U32.to_nat(s),k,e)
  Equal.trans(Nat,U32.to_nat((d + s : U32)),left,right,L.u32_add_nat(d,s,L.lt_rw(left,right,L.pow2(32n),p,fit)),p)

def cell_bridge(+u: U32,+l: U32,+d: U32,+same: Bool,hu: N.lt(1n+U32.to_nat(u),L.pow2(32n)),hl: N.lt(1n+U32.to_nat(l),L.pow2(32n)),
  hd: N.lt(Nat.add(U32.to_nat(d),cost(same)),L.pow2(32n))) -> {U32.to_nat(word_cell(u,l,d,same)) == cell(U32.to_nat(u),U32.to_nat(l),U32.to_nat(d),same) : Nat}:
  +s = Bool.pick(U32,same,0,1)
  +a = (u + 1 : U32)
  +b = (l + 1 : U32)
  +c = (d + s : U32)
  +p : Nat = 1n+U32.to_nat(u)
  +q : Nat = 1n+U32.to_nat(l)
  +r = Nat.add(U32.to_nat(d),cost(same))
  +e : {U32.to_nat(c) == r : Nat} = charged(d,s,cost(same),charge(same),hd)
  min_bridge(U32.min(a,b),c,Nat.min(p,q),r,min_bridge(a,b,p,q,exact_inc(u,hu),exact_inc(l,hl)),e)

def observe(xs: List<&2,U32>) -> List<&2,Nat>:
  match xs:
    case Nil{}: Nil{}
    case Con{h,t}: Con{U32.to_nat(h),observe(t)}

def initial(n: Nat,+i: Nat) -> List<&2,Nat>:
  match n:
    case 0n: [i]
    case 1n+p: i <> initial(p,1n+i)

def row(~A: Data,~eq: A -> A -> Bool,b: List<&2,A>,up: List<&2,Nat>,+x: A,+diag: Nat,+left: Nat) -> List<&2,Nat>:
  match b up:
    case Con{y,bt} Con{+u,ut}:
      +v = cell(u,left,diag,eq(x,y))
      v <> row(~A,~eq,bt,ut,x,u,v)
    case _ _: Nil{}

def last(xs: List<&2,Nat>,+d: Nat) -> Nat:
  match xs:
    case Nil{}: d
    case Con{h,t}: last(t,h)

def go(~A: Data,~eq: A -> A -> Bool,a: List<&2,A>,+b: List<&2,A>,prev: List<&2,Nat>,+i: Nat) -> Nat:
  match a prev:
    case Con{x,at} Con{p,pt}:
      +j : Nat = 1n+i
      go(~A,~eq,at,b,j <> row(~A,~eq,b,pt,x,p,j),j)
    case _ _: last(prev,0n)

def distance(~A: Data,~eq: A -> A -> Bool,a: List<&2,A>,+b: List<&2,A>) -> Nat:
  go(~A,~eq,a,b,initial(List.length(&2,A,b),0n),0n)

def last_bridge(xs: List<&2,U32>,+d: U32) -> {U32.to_nat(T.lev.last(xs,d)) == last(observe(xs),U32.to_nat(d)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{h,t}: last_bridge(t,h)
