import Base
import ./myers-reach-proof.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

# A diagonal after d deletions and i insertions has coordinates (d+x,i+x),
# where x counts matched pairs. Edits may walk past the rectangle; matches may not.
def Probe() -> Type: Nat -> Nat -> Nat -> Bool

def best(~probe: Probe(),+f: Nat,d: Nat,i: Nat) -> Nat:
  match d i:
    case 0n 0n: R.reach(~probe(0n,0n),f,0n)
    case 1n+p 0n: R.reach(~probe(1n+p,0n),f,best(~probe,f,p,0n))
    case 0n 1n+q: R.reach(~probe(0n,1n+q),f,best(~probe,f,0n,q))
    case 1n+ +p 1n+ +q: R.reach(~probe(1n+p,1n+q),f,Nat.max(best(~probe,f,p,1n+q),best(~probe,f,1n+p,q)))

def seed(~probe: Probe(),+f: Nat,d: Nat,i: Nat) -> Nat:
  match d i:
    case 0n 0n: 0n
    case 1n+p 0n: best(~probe,f,p,0n)
    case 0n 1n+q: best(~probe,f,0n,q)
    case 1n+ +p 1n+ +q: Nat.max(best(~probe,f,p,1n+q),best(~probe,f,1n+p,q))

def stop(~probe: Probe(),+f: Nat,d: Nat,i: Nat) -> {R.reach(~probe(d,i),f,seed(~probe,f,d,i)) == best(~probe,f,d,i) : Nat}:
  match d i:
    case 0n 0n: {==}
    case 1n+p 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 1n+q: {==}

type Path<-probe: Probe(),-f: Nat,-d: Nat,-i: Nat,-x: Nat> is Data:
  Origin{dd: {d == 0n : Nat}, ii: {i == 0n : Nat}, fit: N.le(x,f), snake: R.Run(~probe(0n,0n),x,0n)}
  Delete{dp: Nat, start: Nat, span: Nat, dd: {d == 1n+dp : Nat}, xx: {x == Nat.add(span,start) : Nat},
    previous: Path<probe,f,dp,i,start>, fit: N.le(span,f), snake: R.Run(~probe(1n+dp,i),span,start)}
  Insert{ip: Nat, start: Nat, span: Nat, ii: {i == 1n+ip : Nat}, xx: {x == Nat.add(span,start) : Nat},
    previous: Path<probe,f,d,ip,start>, fit: N.le(span,f), snake: R.Run(~probe(d,1n+ip),span,start)}

def extend(~probe: Nat -> Bool,+f: Nat,+x: Nat,+n: Nat,+s: Nat,fit: N.le(n,f),path: R.Run(~probe,n,x),prev: N.le(x,s)) ->
  N.le(Nat.add(n,x),R.reach(~probe,f,s)):
  N.le_trans(Nat.add(n,x),R.reach(~probe,f,x),R.reach(~probe,f,s),R.maximal(~probe,n,f,x,fit,path),R.monotone(~probe,f,x,s,prev))

def delete_bound(~probe: Probe(),+f: Nat,+d: Nat,i: Nat,+x: Nat,+n: Nat,fit: N.le(n,f),path: R.Run(~probe(1n+d,i),n,x),prev: N.le(x,best(~probe,f,d,i))) ->
  N.le(Nat.add(n,x),best(~probe,f,1n+d,i)):
  match i:
    case 0n: extend(~probe(1n+d,0n),f,x,n,best(~probe,f,d,0n),fit,path,prev)
    case 1n+ +p:
      +l = best(~probe,f,d,1n+p)
      +r = best(~probe,f,1n+d,p)
      extend(~probe(1n+d,1n+p),f,x,n,Nat.max(l,r),fit,path,N.le_trans(x,l,Nat.max(l,r),prev,N.le_max_left(l,r)))

def insert_bound(~probe: Probe(),+f: Nat,d: Nat,+i: Nat,+x: Nat,+n: Nat,fit: N.le(n,f),path: R.Run(~probe(d,1n+i),n,x),prev: N.le(x,best(~probe,f,d,i))) ->
  N.le(Nat.add(n,x),best(~probe,f,d,1n+i)):
  match d:
    case 0n: extend(~probe(0n,1n+i),f,x,n,best(~probe,f,0n,i),fit,path,prev)
    case 1n+ +p:
      +l = best(~probe,f,p,1n+i)
      +r = best(~probe,f,1n+p,i)
      extend(~probe(1n+p,1n+i),f,x,n,Nat.max(l,r),fit,path,N.le_trans(x,r,Nat.max(l,r),prev,N.le_max_right(l,r)))

def origin(~probe: Probe(),+f: Nat,+x: Nat,fit: N.le(x,f),path: R.Run(~probe(0n,0n),x,0n)) -> N.le(x,best(~probe,f,0n,0n)):
  %N.add_zero(x) : N.le(_,best(~probe,f,0n,0n))
  R.maximal(~probe(0n,0n),x,f,0n,fit,path)

def upper(~probe: Probe(),~d: Nat,~i: Nat,~x: Nat,+f: Nat,path: Path<probe,f,d,i,x>) -> N.le(x,best(~probe,f,d,i)):
  match path:
    case Origin{de,ie,fit,snake}:
      %Equal.sym(Nat,d,0n,de) : N.le(x,best(~probe,f,_,i))
      %Equal.sym(Nat,i,0n,ie) : N.le(x,best(~probe,f,0n,_))
      origin(~probe,f,x,fit,snake)
    case Delete{+dp,+s,+n,de,xe,prev,fit,snake}:
      %Equal.sym(Nat,d,1n+dp,de) : N.le(x,best(~probe,f,_,i))
      %Equal.sym(Nat,x,Nat.add(n,s),xe) : N.le(_,best(~probe,f,1n+dp,i))
      delete_bound(~probe,f,dp,i,s,n,fit,snake,upper(~probe,~dp,~i,~s,f,prev))
    case Insert{+ip,+s,+n,ie,xe,prev,fit,snake}:
      %Equal.sym(Nat,i,1n+ip,ie) : N.le(x,best(~probe,f,d,_))
      %Equal.sym(Nat,x,Nat.add(n,s),xe) : N.le(_,best(~probe,f,d,1n+ip))
      insert_bound(~probe,f,d,ip,s,n,fit,snake,upper(~probe,~d,~ip,~s,f,prev))

def origin_path(~probe: Probe(),+f: Nat,+end: Nat,found: R.Found<probe(0n,0n),0n,f,end>) -> Path<probe,f,0n,0n,end>:
  R.Found{+n,fit,eq,path} = found
  +e = Equal.trans(Nat,n,Nat.add(n,0n),end,Equal.sym(Nat,Nat.add(n,0n),n,N.add_zero(n)),eq)
  %e : Path<probe,f,0n,0n,_>
  Origin{{==},{==},fit,path}

def delete_path(~probe: Probe(),+f: Nat,+d: Nat,+i: Nat,+start: Nat,+end: Nat,prev: Path<probe,f,d,i,start>,
  found: R.Found<probe(1n+d,i),start,f,end>) -> Path<probe,f,1n+d,i,end>:
  R.Found{+n,fit,eq,path} = found
  Delete{d,start,n,{==},Equal.sym(Nat,Nat.add(n,start),end,eq),prev,fit,path}

def insert_path(~probe: Probe(),+f: Nat,+d: Nat,+i: Nat,+start: Nat,+end: Nat,prev: Path<probe,f,d,i,start>,
  found: R.Found<probe(d,1n+i),start,f,end>) -> Path<probe,f,d,1n+i,end>:
  R.Found{+n,fit,eq,path} = found
  Insert{i,start,n,{==},Equal.sym(Nat,Nat.add(n,start),end,eq),prev,fit,path}

def max_bound(+a: Nat,+b: Nat,+c: Nat,ha: N.le(a,c),hb: N.le(b,c)) -> N.le(Nat.max(a,b),c):
  %Equal.sym(Bool,Nat.is_le(Nat.max(a,b),c),Bool.and(Nat.is_le(a,c),Nat.is_le(b,c)),N.max_le(a,b,c)) : {_ == True{} : Bool}
  %Equal.sym(Bool,Nat.is_le(a,c),True{},ha) : {Bool.and(_,Nat.is_le(b,c)) == True{} : Bool}
  hb

def pick_path(~probe: Probe(),take_right: Bool,+f: Nat,+d: Nat,+i: Nat,+l: Nat,+r: Nat,left: Path<probe,f,d,1n+i,l>,
  right: Path<probe,f,1n+d,i,r>,e: {Nat.is_lt(l,r) == take_right : Bool}) ->
  Path<probe,f,1n+d,1n+i,R.reach(~probe(1n+d,1n+i),f,Nat.max(l,r))>:
  match take_right:
    case False{}:
      +eq = N.le_antisymm(l,Nat.max(l,r),N.le_max_left(l,r),max_bound(l,r,l,N.le_refl(l),N.le_of_not_lt(l,r,e)))
      %eq : Path<probe,f,1n+d,1n+i,R.reach(~probe(1n+d,1n+i),f,_)>
      delete_path(~probe,f,d,1n+i,l,R.reach(~probe(1n+d,1n+i),f,l),left,R.attained(~probe(1n+d,1n+i),f,l))
    case True{}:
      +eq = N.le_antisymm(r,Nat.max(l,r),N.le_max_right(l,r),max_bound(l,r,r,N.le_of_lt(l,r,e),N.le_refl(r)))
      %eq : Path<probe,f,1n+d,1n+i,R.reach(~probe(1n+d,1n+i),f,_)>
      insert_path(~probe,f,1n+d,i,r,R.reach(~probe(1n+d,1n+i),f,r),right,R.attained(~probe(1n+d,1n+i),f,r))

def attained(~probe: Probe(),+f: Nat,d: Nat,i: Nat) -> Path<probe,f,d,i,best(~probe,f,d,i)>:
  match d i:
    case 0n 0n: origin_path(~probe,f,R.reach(~probe(0n,0n),f,0n),R.attained(~probe(0n,0n),f,0n))
    case 1n+ +p 0n:
      +s = best(~probe,f,p,0n)
      delete_path(~probe,f,p,0n,s,R.reach(~probe(1n+p,0n),f,s),attained(~probe,f,p,0n),R.attained(~probe(1n+p,0n),f,s))
    case 0n 1n+ +q:
      +s = best(~probe,f,0n,q)
      insert_path(~probe,f,0n,q,s,R.reach(~probe(0n,1n+q),f,s),attained(~probe,f,0n,q),R.attained(~probe(0n,1n+q),f,s))
    case 1n+ +p 1n+ +q:
      +l = best(~probe,f,p,1n+q)
      +r = best(~probe,f,1n+p,q)
      pick_path(~probe,Nat.is_lt(l,r),f,p,q,l,r,attained(~probe,f,p,1n+q),attained(~probe,f,1n+p,q),{==})
