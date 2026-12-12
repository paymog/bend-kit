import Base
import ./text.bend as T
import ./myers-reach-proof.bend as R
import ./myers-snake-proof.bend as S

import ./myers-coordinate-proof.bend as K
import ./myers-frontier-proof.bend as F

def hit(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+rev: Bool,+g: T.Geo,lookup_state: E,+d: Nat,+i: Nat,+p: Nat) -> Bool:
  +u = K.axis(U32.from_nat(d),p)
  +v = K.axis(U32.from_nat(i),p)
  S.hit(~E,~A,~eq,S.inside(g,u,v),at_a,at_b,lookup_state,rev,g,u,v)

type Env<E: Data> is Data:
  Env{state: E, rev: Bool, geo: T.Geo}

def probe(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,env: Env<E>,+d: Nat,+i: Nat,+p: Nat) -> Bool:
  Env{state,rev,g} = env
  hit(~E,~A,~eq,~at_a,~at_b,rev,g,state,d,i,p)

def packed(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,+rev: Bool,
  +look: S.Lookup(E,A,a,b,at_a,at_b,lookup_state,rev,g),
  fuel: Nat,ok: Bool,+d: Nat,+i: Nat,+p: Nat,same: {hit(~E,~A,~eq,~at_a,~at_b,rev,g,lookup_state,d,i,p) == ok : Bool}) ->
  {T.snake(~A,~eq,fuel,(a,b,ok),rev,g,K.axis(U32.from_nat(d),p),K.axis(U32.from_nat(i),p)) ==
    (a,b,K.axis(U32.from_nat(d),R.reach(~F.At<Env<E>>,~F.at(~Env<E>,~probe(~E,~A,~eq,~at_a,~at_b)),F.At{Env{lookup_state,rev,g},d,i},fuel,p))) : Array<A> & Array<A> & U32}:
  match fuel ok:
    case 0n _: {==}
    case 1n+f False{}:
      %Equal.sym(Bool,hit(~E,~A,~eq,~at_a,~at_b,rev,g,lookup_state,d,i,p),False{},same) :
        {(a,b,K.axis(U32.from_nat(d),p)) == (a,b,K.axis(U32.from_nat(d),Bool.pick(Nat,_,R.reach(~F.At<Env<E>>,~F.at(~Env<E>,~probe(~E,~A,~eq,~at_a,~at_b)),F.At{Env{lookup_state,rev,g},d,i},f,1n+p),p))) : Array<A> & Array<A> & U32}
      {==}
    case 1n+ +f True{}:
      +u = K.axis(U32.from_nat(d),1n+p)
      +v = K.axis(U32.from_nat(i),1n+p)
      +out = K.axis(U32.from_nat(d),R.reach(~F.At<Env<E>>,~F.at(~Env<E>,~probe(~E,~A,~eq,~at_a,~at_b)),F.At{Env{lookup_state,rev,g},d,i},f,1n+p))
      +q = hit(~E,~A,~eq,~at_a,~at_b,rev,g,lookup_state,d,i,1n+p)
      %Equal.sym(Bool,hit(~E,~A,~eq,~at_a,~at_b,rev,g,lookup_state,d,i,p),True{},same) :
        {T.snake(~A,~eq,f,T.probe(~A,~eq,a,b,rev,g,U32.add(K.axis(U32.from_nat(d),p),1),U32.add(K.axis(U32.from_nat(i),p),1)),rev,g,U32.add(K.axis(U32.from_nat(d),p),1),U32.add(K.axis(U32.from_nat(i),p),1)) ==
          (a,b,K.axis(U32.from_nat(d),Bool.pick(Nat,_,R.reach(~F.At<Env<E>>,~F.at(~Env<E>,~probe(~E,~A,~eq,~at_a,~at_b)),F.At{Env{lookup_state,rev,g},d,i},f,1n+p),p))) : Array<A> & Array<A> & U32}
      %Equal.sym(U32,U32.add(K.axis(U32.from_nat(d),p),1),u,K.axis_step(U32.from_nat(d),p)) :
        {T.snake(~A,~eq,f,T.probe(~A,~eq,a,b,rev,g,_,U32.add(K.axis(U32.from_nat(i),p),1)),rev,g,_,U32.add(K.axis(U32.from_nat(i),p),1)) == (a,b,out) : Array<A> & Array<A> & U32}
      %Equal.sym(U32,U32.add(K.axis(U32.from_nat(i),p),1),v,K.axis_step(U32.from_nat(i),p)) :
        {T.snake(~A,~eq,f,T.probe(~A,~eq,a,b,rev,g,u,_),rev,g,u,_) == (a,b,out) : Array<A> & Array<A> & U32}
      %Equal.sym(Array<A> & Array<A> & Bool,T.probe(~A,~eq,a,b,rev,g,u,v),(a,b,q),
        S.probe_at(~E,~A,~eq,~at_a,~at_b,lookup_state,S.inside(g,u,v),a,b,rev,g,u,v,{==},look)) :
        {T.snake(~A,~eq,f,_,rev,g,u,v) == (a,b,out) : Array<A> & Array<A> & U32}
      packed(~E,~A,~eq,~at_a,~at_b,lookup_state,a,b,g,rev,look,f,q,d,i,1n+p,{==})

def slide(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,+rev: Bool,
  +look: S.Lookup(E,A,a,b,at_a,at_b,lookup_state,rev,g),+d: Nat,+i: Nat,+p: Nat) ->
  {T.slide(~A,~eq,a,b,rev,g,K.axis(U32.from_nat(d),p),K.axis(U32.from_nat(i),p)) ==
    (a,b,K.axis(U32.from_nat(d),R.reach(~F.At<Env<E>>,~F.at(~Env<E>,~probe(~E,~A,~eq,~at_a,~at_b)),F.At{Env{lookup_state,rev,g},d,i},U32.to_nat(T.geo.n(g)),p))) : Array<A> & Array<A> & U32}:
  +u = K.axis(U32.from_nat(d),p)
  +v = K.axis(U32.from_nat(i),p)
  +same = hit(~E,~A,~eq,~at_a,~at_b,rev,g,lookup_state,d,i,p)
  +f = U32.to_nat(T.geo.n(g))
  +out = K.axis(U32.from_nat(d),R.reach(~F.At<Env<E>>,~F.at(~Env<E>,~probe(~E,~A,~eq,~at_a,~at_b)),F.At{Env{lookup_state,rev,g},d,i},f,p))
  %Equal.sym(Array<A> & Array<A> & Bool,T.probe(~A,~eq,a,b,rev,g,u,v),(a,b,same),
    S.probe_at(~E,~A,~eq,~at_a,~at_b,lookup_state,S.inside(g,u,v),a,b,rev,g,u,v,{==},look)) :
    {T.snake(~A,~eq,f,_,rev,g,u,v) == (a,b,out) : Array<A> & Array<A> & U32}
  packed(~E,~A,~eq,~at_a,~at_b,lookup_state,a,b,g,rev,look,f,same,d,i,p,{==})
