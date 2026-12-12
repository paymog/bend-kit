import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-proof.bend as F
import ./myers-reach-proof.bend as R
import ./myers-snake-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def x_at(~E: Data,~p: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+d: Nat,+i: Nat) -> U32:
  K.axis(U32.from_nat(d),F.best(~E,~p,env,f,d,i))

def slide(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,+rev: Bool,
  +look: S.Lookup(E,A,a,b,at_a,at_b,lookup_state,rev,g),+d: Nat,+i: Nat,+p: Nat) ->
  {T.slide(~A,~eq,a,b,rev,g,K.axis(U32.from_nat(d),p),U32.sub(K.axis(U32.from_nat(d),p),U32.sub(U32.from_nat(d),U32.from_nat(i)))) ==
   (a,b,K.axis(U32.from_nat(d),R.reach(~F.At<D.Env<E>>,~F.at(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b)),F.At{D.Env{lookup_state,rev,g},d,i},U32.to_nat(T.geo.n(g)),p))) : Array<A> & Array<A> & U32}:
  +u = U32.from_nat(d)
  +v = U32.from_nat(i)
  %Equal.sym(U32,U32.sub(K.axis(u,p),U32.sub(u,v)),K.axis(v,p),K.axis_pair(u,v,p)) :
    {T.slide(~A,~eq,a,b,rev,g,K.axis(u,p),_) == (a,b,K.axis(u,R.reach(~F.At<D.Env<E>>,~F.at(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b)),F.At{D.Env{lookup_state,rev,g},d,i},U32.to_nat(T.geo.n(g)),p))) : Array<A> & Array<A> & U32}
  D.slide(~E,~A,~eq,~at_a,~at_b,lookup_state,a,b,g,rev,look,d,i,p)

def update_slide(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,+rev: Bool,
  +look: S.Lookup(E,A,a,b,at_a,at_b,lookup_state,rev,g),+d: Nat,+i: Nat,+p: U32,
  exact: {p == K.axis(U32.from_nat(d),F.seed(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)) : U32}) ->
  {T.slide(~A,~eq,a,b,rev,g,p,U32.sub(p,U32.sub(U32.from_nat(d),U32.from_nat(i)))) ==
    (a,b,x_at(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)) : Array<A> & Array<A> & U32}:
  +seed = F.seed(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)
  +k = U32.sub(U32.from_nat(d),U32.from_nat(i))
  %Equal.sym(U32,p,K.axis(U32.from_nat(d),seed),exact) :
    {T.slide(~A,~eq,a,b,rev,g,_,U32.sub(_,k)) == (a,b,x_at(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)) : Array<A> & Array<A> & U32}
  %F.stop(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i) :
    {T.slide(~A,~eq,a,b,rev,g,K.axis(U32.from_nat(d),seed),U32.sub(K.axis(U32.from_nat(d),seed),k)) == (a,b,K.axis(U32.from_nat(d),_)) : Array<A> & Array<A> & U32}
  slide(~E,~A,~eq,~at_a,~at_b,lookup_state,a,b,g,rev,look,d,i,seed)

def update(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,+rev: Bool,+w: Array<U32>,
  +look: S.Lookup(E,A,a,b,at_a,at_b,lookup_state,rev,g),+d: Nat,+i: Nat,+r: U32,+k: U32,+depth: Nat,+xs: C.Words(),+width: N.lt(depth,32n),
  diagonal: {k == U32.sub(U32.from_nat(d),U32.from_nat(i)) : U32},
  low: N.lt(U32.to_nat(C.left(g,k)),L.pow2(depth)),high: N.lt(U32.to_nat(C.right(g,k)),L.pow2(depth)),mid: N.lt(U32.to_nat(C.at(g,k)),L.pow2(depth)),
  seed: {C.start(xs,g,r,k) == K.axis(U32.from_nat(d),F.seed(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)) : U32}) ->
  {T.at(~A,~eq,rev,T.ctx.mk(~A,rev,a,b,C.array(depth,xs),w),g,r,k) ==
    T.at.chk(~A,C.on(rev,g,r,k),a,b,C.array(depth,C.write(xs,C.at(g,k),x_at(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i))),
      w,rev,g,k,x_at(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i),C.start(xs,g,r,k)) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  +out = x_at(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)
  +p = C.start(xs,g,r,k)
  C.cell(~A,~eq,~a,~b,~w,rev,g,r,k,depth,xs,out,width,low,high,mid,
    (%Equal.sym(U32,k,U32.sub(U32.from_nat(d),U32.from_nat(i)),diagonal) :
      {T.slide(~A,~eq,a,b,rev,g,p,U32.sub(p,_)) == (a,b,out) : Array<A> & Array<A> & U32};
     update_slide(~E,~A,~eq,~at_a,~at_b,lookup_state,a,b,g,rev,look,d,i,p,seed)))
