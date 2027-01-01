import Base
import ./myers-reach-proof.bend as R
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

# A diagonal after d deletions and i insertions has coordinates (d+x,i+x),
# where x counts matched pairs. Edits may walk past the rectangle; matches may not.
def Probe() -> Type: Nat -> Nat -> Nat -> Bool

type At<E: Data> is Data:
  At{env: E, deletions: Nat, insertions: Nat}

def at(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,loc: At<E>,x: Nat) -> Bool:
  At{e,d,i} = loc
  probe(e,d,i,x)

def best(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,d: Nat,i: Nat) -> Nat:
  match d i:
    case 0n 0n: R.reach(~At<E>,~at(~E,~probe),At{env,0n,0n},f,0n)
    case 1n+ +p 0n: R.reach(~At<E>,~at(~E,~probe),At{env,1n+p,0n},f,best(~E,~probe,env,f,p,0n))
    case 0n 1n+ +q: R.reach(~At<E>,~at(~E,~probe),At{env,0n,1n+q},f,best(~E,~probe,env,f,0n,q))
    case 1n+ +p 1n+ +q: R.reach(~At<E>,~at(~E,~probe),At{env,1n+p,1n+q},f,Nat.max(best(~E,~probe,env,f,p,1n+q),best(~E,~probe,env,f,1n+p,q)))

def seed(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,d: Nat,i: Nat) -> Nat:
  match d i:
    case 0n 0n: 0n
    case 1n+p 0n: best(~E,~probe,env,f,p,0n)
    case 0n 1n+q: best(~E,~probe,env,f,0n,q)
    case 1n+ +p 1n+ +q: Nat.max(best(~E,~probe,env,f,p,1n+q),best(~E,~probe,env,f,1n+p,q))

def stop(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,d: Nat,i: Nat) -> {R.reach(~At<E>,~at(~E,~probe),At{env,d,i},f,seed(~E,~probe,env,f,d,i)) == best(~E,~probe,env,f,d,i) : Nat}:
  match d i:
    case 0n 0n: {==}
    case 1n+p 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 1n+q: {==}

type Path<-probe: Probe(),-f: Nat,-d: Nat,-i: Nat,-x: Nat> is Data:
  Origin{dd: {d == 0n : Nat}, ii: {i == 0n : Nat}, fit: N.le(x,f), snake: R.Run(probe(0n,0n),x,0n)}
  Delete{dp: Nat, start: Nat, span: Nat, dd: {d == 1n+dp : Nat}, xx: {x == Nat.add(span,start) : Nat},
    previous: Path<probe,f,dp,i,start>, fit: N.le(span,f), snake: R.Run(probe(1n+dp,i),span,start)}
  Insert{ip: Nat, start: Nat, span: Nat, ii: {i == 1n+ip : Nat}, xx: {x == Nat.add(span,start) : Nat},
    previous: Path<probe,f,d,ip,start>, fit: N.le(span,f), snake: R.Run(probe(d,1n+ip),span,start)}

def extend(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+d: Nat,+i: Nat,+f: Nat,+x: Nat,+n: Nat,+s: Nat,fit: N.le(n,f),path: R.Run((p0 => probe(env,d,i,p0)),n,x),prev: N.le(x,s)) ->
  N.le(Nat.add(n,x),R.reach(~At<E>,~at(~E,~probe),At{env,d,i},f,s)):
  N.le_trans(Nat.add(n,x),R.reach(~At<E>,~at(~E,~probe),At{env,d,i},f,x),R.reach(~At<E>,~at(~E,~probe),At{env,d,i},f,s),R.maximal(~At<E>,~at(~E,~probe),At{env,d,i},n,f,x,fit,path),R.monotone(~At<E>,~at(~E,~probe),At{env,d,i},f,x,s,prev))

def delete_bound(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+d: Nat,i: Nat,+x: Nat,+n: Nat,fit: N.le(n,f),path: R.Run((p0 => probe(env,1n+d,i,p0)),n,x),prev: N.le(x,best(~E,~probe,env,f,d,i))) ->
  N.le(Nat.add(n,x),best(~E,~probe,env,f,1n+d,i)):
  match i:
    case 0n: extend(~E,~probe,env,1n+d,0n,f,x,n,best(~E,~probe,env,f,d,0n),fit,path,prev)
    case 1n+ +p:
      +l = best(~E,~probe,env,f,d,1n+p)
      +r = best(~E,~probe,env,f,1n+d,p)
      extend(~E,~probe,env,1n+d,1n+p,f,x,n,Nat.max(l,r),fit,path,N.le_trans(x,l,Nat.max(l,r),prev,N.le_max_left(l,r)))

def insert_bound(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,d: Nat,+i: Nat,+x: Nat,+n: Nat,fit: N.le(n,f),path: R.Run((p0 => probe(env,d,1n+i,p0)),n,x),prev: N.le(x,best(~E,~probe,env,f,d,i))) ->
  N.le(Nat.add(n,x),best(~E,~probe,env,f,d,1n+i)):
  match d:
    case 0n: extend(~E,~probe,env,0n,1n+i,f,x,n,best(~E,~probe,env,f,0n,i),fit,path,prev)
    case 1n+ +p:
      +l = best(~E,~probe,env,f,p,1n+i)
      +r = best(~E,~probe,env,f,1n+p,i)
      extend(~E,~probe,env,1n+p,1n+i,f,x,n,Nat.max(l,r),fit,path,N.le_trans(x,r,Nat.max(l,r),prev,N.le_max_right(l,r)))

def origin(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+x: Nat,fit: N.le(x,f),path: R.Run((p0 => probe(env,0n,0n,p0)),x,0n)) -> N.le(x,best(~E,~probe,env,f,0n,0n)):
  %N.add_zero(x) : N.le(_,best(~E,~probe,env,f,0n,0n))
  R.maximal(~At<E>,~at(~E,~probe),At{env,0n,0n},x,f,0n,fit,path)

def delete_height(+d: Nat,+i: Nat,+dp: Nat,+g: Nat,e: {d == 1n+dp : Nat},h: N.le(Nat.add(d,i),g)) ->
  N.le(1n+Nat.add(dp,i),g):
  %e : N.le(Nat.add(_,i),g)
  h

def insert_height(+d: Nat,+i: Nat,+ip: Nat,+g: Nat,e: {i == 1n+ip : Nat},h: N.le(Nat.add(d,i),g)) ->
  N.le(1n+Nat.add(d,ip),g):
  %N.add_succ(d,ip) : N.le(_,g)
  %e : N.le(Nat.add(d,_),g)
  h

def upper_count(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,fuel: Nat,
  +env: E,+d: Nat,+i: Nat,+x: Nat,+f: Nat,path: Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,d,i,x>,credit: N.le(Nat.add(d,i),fuel)) ->
  N.le(x,best(~E,~probe,env,f,d,i)):
  match fuel path:
    case _ Origin{de,ie,fit,snake}:
      %Equal.sym(Nat,d,0n,de) : N.le(x,best(~E,~probe,env,f,_,i))
      %Equal.sym(Nat,i,0n,ie) : N.le(x,best(~E,~probe,env,f,0n,_))
      origin(~E,~probe,env,f,x,fit,snake)
    case 0n Delete{+dp,_,_,de,_,_,_,_}:
      Empty.absurd(N.le(x,best(~E,~probe,env,f,d,i)),P.ft(delete_height(d,i,dp,0n,de,credit)))
    case 0n Insert{+ip,_,_,ie,_,_,_,_}:
      Empty.absurd(N.le(x,best(~E,~probe,env,f,d,i)),P.ft(insert_height(d,i,ip,0n,ie,credit)))
    case 1n+ +g Delete{+dp,+s,+n,+de,xe,prev,fit,snake}:
      %Equal.sym(Nat,d,1n+dp,de) : N.le(x,best(~E,~probe,env,f,_,i))
      %Equal.sym(Nat,x,Nat.add(n,s),xe) : N.le(_,best(~E,~probe,env,f,1n+dp,i))
      delete_bound(~E,~probe,env,f,dp,i,s,n,fit,snake,upper_count(~E,~probe,g,env,dp,i,s,f,prev,
        N.le_of_succ_le_succ(Nat.add(dp,i),g,delete_height(d,i,dp,1n+g,de,credit))))
    case 1n+ +g Insert{+ip,+s,+n,+ie,xe,prev,fit,snake}:
      %Equal.sym(Nat,i,1n+ip,ie) : N.le(x,best(~E,~probe,env,f,d,_))
      %Equal.sym(Nat,x,Nat.add(n,s),xe) : N.le(_,best(~E,~probe,env,f,d,1n+ip))
      insert_bound(~E,~probe,env,f,d,ip,s,n,fit,snake,upper_count(~E,~probe,g,env,d,ip,s,f,prev,
        N.le_of_succ_le_succ(Nat.add(d,ip),g,insert_height(d,i,ip,1n+g,ie,credit))))

def upper(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+d: Nat,+i: Nat,+x: Nat,+f: Nat,
  path: Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,d,i,x>) -> N.le(x,best(~E,~probe,env,f,d,i)):
  +credit = Nat.add(d,i)
  upper_count(~E,~probe,credit,env,d,i,x,f,path,N.le_refl(credit))

def origin_path(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+end: Nat,found: R.Found<(p0 => probe(env,0n,0n,p0)),0n,f,end>) -> Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,0n,0n,end>:
  R.Found{+n,fit,eq,path} = found
  +e = Equal.trans(Nat,n,Nat.add(n,0n),end,Equal.sym(Nat,Nat.add(n,0n),n,N.add_zero(n)),eq)
  %e : Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,0n,0n,_>
  Origin{{==},{==},fit,path}

def delete_path(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+d: Nat,+i: Nat,+start: Nat,+end: Nat,prev: Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,d,i,start>,
  found: R.Found<(p0 => probe(env,1n+d,i,p0)),start,f,end>) -> Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,1n+d,i,end>:
  R.Found{+n,fit,eq,path} = found
  Delete{d,start,n,{==},Equal.sym(Nat,Nat.add(n,start),end,eq),prev,fit,path}

def insert_path(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+d: Nat,+i: Nat,+start: Nat,+end: Nat,prev: Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,d,i,start>,
  found: R.Found<(p0 => probe(env,d,1n+i,p0)),start,f,end>) -> Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,d,1n+i,end>:
  R.Found{+n,fit,eq,path} = found
  Insert{i,start,n,{==},Equal.sym(Nat,Nat.add(n,start),end,eq),prev,fit,path}

def max_bound(+a: Nat,+b: Nat,+c: Nat,ha: N.le(a,c),hb: N.le(b,c)) -> N.le(Nat.max(a,b),c):
  %Equal.sym(Bool,Nat.is_le(Nat.max(a,b),c),Bool.and(Nat.is_le(a,c),Nat.is_le(b,c)),N.max_le(a,b,c)) : {_ == True{} : Bool}
  %Equal.sym(Bool,Nat.is_le(a,c),True{},ha) : {Bool.and(_,Nat.is_le(b,c)) == True{} : Bool}
  hb

def pick_path(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,take_right: Bool,+f: Nat,+d: Nat,+i: Nat,+l: Nat,+r: Nat,left: Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,d,1n+i,l>,
  right: Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,1n+d,i,r>,e: {Nat.is_lt(l,r) == take_right : Bool}) ->
  Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,1n+d,1n+i,R.reach(~At<E>,~at(~E,~probe),At{env,1n+d,1n+i},f,Nat.max(l,r))>:
  match take_right:
    case False{}:
      +eq = N.le_antisymm(l,Nat.max(l,r),N.le_max_left(l,r),max_bound(l,r,l,N.le_refl(l),N.le_of_not_lt(l,r,e)))
      %eq : Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,1n+d,1n+i,R.reach(~At<E>,~at(~E,~probe),At{env,1n+d,1n+i},f,_)>
      delete_path(~E,~probe,env,f,d,1n+i,l,R.reach(~At<E>,~at(~E,~probe),At{env,1n+d,1n+i},f,l),left,R.attained(~At<E>,~at(~E,~probe),At{env,1n+d,1n+i},f,l))
    case True{}:
      +eq = N.le_antisymm(r,Nat.max(l,r),N.le_max_right(l,r),max_bound(l,r,r,N.le_of_lt(l,r,e),N.le_refl(r)))
      %eq : Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,1n+d,1n+i,R.reach(~At<E>,~at(~E,~probe),At{env,1n+d,1n+i},f,_)>
      insert_path(~E,~probe,env,f,1n+d,i,r,R.reach(~At<E>,~at(~E,~probe),At{env,1n+d,1n+i},f,r),right,R.attained(~At<E>,~at(~E,~probe),At{env,1n+d,1n+i},f,r))

def attained(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,d: Nat,i: Nat) -> Path<(d0 => i0 => p0 => probe(env,d0,i0,p0)),f,d,i,best(~E,~probe,env,f,d,i)>:
  match d i:
    case 0n 0n: origin_path(~E,~probe,env,f,R.reach(~At<E>,~at(~E,~probe),At{env,0n,0n},f,0n),R.attained(~At<E>,~at(~E,~probe),At{env,0n,0n},f,0n))
    case 1n+ +p 0n:
      +s = best(~E,~probe,env,f,p,0n)
      delete_path(~E,~probe,env,f,p,0n,s,R.reach(~At<E>,~at(~E,~probe),At{env,1n+p,0n},f,s),attained(~E,~probe,env,f,p,0n),R.attained(~At<E>,~at(~E,~probe),At{env,1n+p,0n},f,s))
    case 0n 1n+ +q:
      +s = best(~E,~probe,env,f,0n,q)
      insert_path(~E,~probe,env,f,0n,q,s,R.reach(~At<E>,~at(~E,~probe),At{env,0n,1n+q},f,s),attained(~E,~probe,env,f,0n,q),R.attained(~At<E>,~at(~E,~probe),At{env,0n,1n+q},f,s))
    case 1n+ +p 1n+ +q:
      +l = best(~E,~probe,env,f,p,1n+q)
      +r = best(~E,~probe,env,f,1n+p,q)
      pick_path(~E,~probe,env,Nat.is_lt(l,r),f,p,q,l,r,attained(~E,~probe,env,f,p,1n+q),attained(~E,~probe,env,f,1n+p,q),{==})
