import Base
import ./text.bend as T
import ./distance-model-proof.bend as D
import ./distance-row-proof.bend as R
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def Init(+n: Nat,+i: U32) -> Type:
  {D.observe(T.lev.init(n,i)) == D.initial(n,U32.to_nat(i)) : List<&2,Nat>} & R.Bounded(U32.to_nat(i),T.lev.init(n,i))

def init_step(+p: Nat,+i: U32,+e: {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat},r: Init(p,(i + 1 : U32))) -> Init(1n+p,i):
  (eq,bound) = r
  +j = (i + 1 : U32)
  +n = U32.to_nat(i)
  +same : {D.observe(T.lev.init(1n+p,i)) == D.initial(1n+p,n) : List<&2,Nat>} =
    (%e : {n <> D.observe(T.lev.init(p,j)) == n <> D.initial(p,_) : List<&2,Nat>}
     Equal.cong(List<&2,Nat>,List<&2,Nat>,t => n <> t,D.observe(T.lev.init(p,j)),D.initial(p,U32.to_nat(j)),eq))
  (same,(N.le_refl(n),(%e : R.Bounded(_,T.lev.init(p,j)); bound)))

def init(n: Nat,+i: U32,+cap: Nat,+cap_eq: {cap == L.pow2(32n) : Nat},fit: N.lt(Nat.add(U32.to_nat(i),n),cap)) -> Init(n,i):
  match n:
    case 0n: ({==},(N.le_refl(U32.to_nat(i)),Unit{}))
    case 1n++p:
      +x = U32.to_nat(i)
      +j = (i + 1 : U32)
      +w : Nat = 1n+x
      +next = L.lt_rw(Nat.add(w,p),Nat.add(x,1n+p),cap,P.add_succ(x,p),fit)
      +inc = R.limit(w,cap,cap_eq,N.lt_of_le_of_lt(w,Nat.add(w,p),cap,N.le_add_right(w,p),next))
      +e = D.exact_inc(i,inc)
      +sum = Equal.cong(Nat,Nat,k => Nat.add(k,p),U32.to_nat(j),w,e)
      init_step(p,i,e,init(p,j,cap,cap_eq,L.lt_rw(Nat.add(U32.to_nat(j),p),Nat.add(w,p),cap,sum,next)))

def close_go(~A: Data,~eq: A -> A -> Bool,+at: List<&2,A>,+b: List<&2,A>,+pt: List<&2,U32>,+x: A,+i: U32,+p0: U32,
  +e: {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat},r: R.Row(~A,~eq,b,pt,x,p0,(i + 1 : U32),U32.to_nat(i)),
  next: @h:R.Bounded(U32.to_nat((i + 1 : U32)),(i + 1 : U32) <> T.lev.row(~A,~eq,b,pt,x,p0,(i + 1 : U32))) ->
    {U32.to_nat(T.lev.go(~A,~eq,at,b,(i + 1 : U32) <> T.lev.row(~A,~eq,b,pt,x,p0,(i + 1 : U32)),(i + 1 : U32))) ==
      D.go(~A,~eq,at,b,D.observe((i + 1 : U32) <> T.lev.row(~A,~eq,b,pt,x,p0,(i + 1 : U32))),U32.to_nat((i + 1 : U32))) : Nat}) ->
  {U32.to_nat(T.lev.go(~A,~eq,x <> at,b,p0 <> pt,i)) == D.go(~A,~eq,x <> at,b,D.observe(p0 <> pt),U32.to_nat(i)) : Nat}:
  (same,bound) = r
  +j = (i + 1 : U32)
  +k = U32.to_nat(j)
  +old = U32.to_nat(p0)
  +n : Nat = 1n+U32.to_nat(i)
  +tail = T.lev.row(~A,~eq,b,pt,x,p0,j)
  bound0 : R.Bounded(k,j <> tail) = (N.le_refl(k),(%Equal.sym(Nat,k,n,e) : R.Bounded(1n+_,tail); bound))
  %e : {U32.to_nat(T.lev.go(~A,~eq,at,b,j <> tail,j)) == D.go(~A,~eq,at,b,_ <> D.row(~A,~eq,b,D.observe(pt),x,old,_),_) : Nat}
  %same : {U32.to_nat(T.lev.go(~A,~eq,at,b,j <> tail,j)) == D.go(~A,~eq,at,b,k <> _,k) : Nat}
  next(bound0)

def go(~A: Data,~eq: A -> A -> Bool,+a: List<&2,A>,+b: List<&2,A>,+prev: List<&2,U32>,+i: U32,+cap: Nat,
  +cap_eq: {cap == L.pow2(32n) : Nat},bound: R.Bounded(U32.to_nat(i),prev),
  budget: N.lt(Nat.add(Nat.add(U32.to_nat(i),List.length(&2,A,a)),List.length(&2,A,b)),cap)) ->
  {U32.to_nat(T.lev.go(~A,~eq,a,b,prev,i)) == D.go(~A,~eq,a,b,D.observe(prev),U32.to_nat(i)) : Nat}:
  match a prev:
    case Con{+x,+at} Con{+p0,+pt}:
      (diag,up) = bound
      +r = U32.to_nat(i)
      +j = (i + 1 : U32)
      +s : Nat = 1n+r
      +m = List.length(&2,A,at)
      +n = List.length(&2,A,b)
      +z = Nat.add(Nat.add(s,m),n)
      +eq_size = Equal.cong(Nat,Nat,t => Nat.add(t,n),Nat.add(s,m),Nat.add(r,1n+m),P.add_succ(r,m))
      +fit = L.lt_rw(z,Nat.add(Nat.add(r,1n+m),n),cap,eq_size,budget)
      +linear = N.add_le_add_right(s,Nat.add(s,m),n,N.le_add_right(s,m))
      +row_fit = N.lt_of_le_of_lt(Nat.add(s,n),z,cap,linear,fit)
      +inc = R.limit(s,cap,cap_eq,N.lt_of_le_of_lt(s,Nat.add(s,n),cap,N.le_add_right(s,n),row_fit))
      +e = D.exact_inc(i,inc)
      +tail = T.lev.row(~A,~eq,b,pt,x,p0,j)
      +next_eq = Equal.cong(Nat,Nat,k => Nat.add(Nat.add(k,m),n),U32.to_nat(j),s,e)
      +next_fit = L.lt_rw(Nat.add(Nat.add(U32.to_nat(j),m),n),z,cap,next_eq,fit)
      +left : N.le(U32.to_nat(j),s) = (%Equal.sym(Nat,U32.to_nat(j),s,e) : N.le(_,s); N.le_refl(s))
      close_go(~A,~eq,at,b,pt,x,i,p0,e,R.row(~A,~eq,b,pt,x,p0,j,r,cap,cap_eq,up,left,diag,row_fit),
        h => go(~A,~eq,at,b,j <> tail,j,cap,cap_eq,h,next_fit))
    case Nil{} _:
      D.last_bridge(prev,0)
    case _ Nil{}:
      {==}

def finish(~A: Data,~eq: A -> A -> Bool,+a: List<&2,A>,+b: List<&2,A>,+cap: Nat,+cap_eq: {cap == L.pow2(32n) : Nat},
  budget: N.lt(Nat.add(List.length(&2,A,a),List.length(&2,A,b)),cap),r: Init(List.length(&2,A,b),0)) ->
  {U32.to_nat(T.edit_distance(~A,~eq,a,b)) == D.distance(~A,~eq,a,b) : Nat}:
  (e,h) = r
  +n = List.length(&2,A,b)
  %e : {U32.to_nat(T.lev.go(~A,~eq,a,b,T.lev.init(n,0),0)) == D.go(~A,~eq,a,b,_,0n) : Nat}
  go(~A,~eq,a,b,T.lev.init(n,0),0,cap,cap_eq,h,budget)

def distance(~A: Data,~eq: A -> A -> Bool,+a: List<&2,A>,+b: List<&2,A>,+cap: Nat,+cap_eq: {cap == L.pow2(32n) : Nat},
  +budget: N.lt(Nat.add(List.length(&2,A,a),List.length(&2,A,b)),cap)) -> {U32.to_nat(T.edit_distance(~A,~eq,a,b)) == D.distance(~A,~eq,a,b) : Nat}:
  +m = List.length(&2,A,a)
  +n = List.length(&2,A,b)
  +init_fit = N.lt_of_le_of_lt(n,Nat.add(m,n),cap,N.le_add_left(n,m),budget)
  finish(~A,~eq,a,b,cap,cap_eq,budget,init(n,0,cap,cap_eq,init_fit))
