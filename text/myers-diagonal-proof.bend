import Base
import ./text.bend as T
import ./myers-reach-proof.bend as R
import ./myers-snake-proof.bend as S

def next_axis(~axis: Nat -> U32) -> Type:
  @+p: Nat -> {U32.add(axis(p),1) == axis(1n+p) : U32}

def hit(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,~x: Nat -> U32,~y: Nat -> U32,
  +rev: Bool,+g: T.Geo,+p: Nat) -> Bool:
  S.hit(~A,~eq,S.inside(g,x(p),y(p)),at_a,at_b,rev,g,x(p),y(p))

def packed(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,~a: Array<A>,~b: Array<A>,~g: T.Geo,~rev: Bool,
  ~x: Nat -> U32,~y: Nat -> U32,~nx: next_axis(~x),~ny: next_axis(~y),~look: S.Lookup(A,a,b,at_a,at_b,rev,g),
  fuel: Nat,ok: Bool,+p: Nat,same: {hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,p) == ok : Bool}) ->
  {T.snake(~A,~eq,fuel,(a,b,ok),rev,g,x(p),y(p)) ==
    (a,b,x(R.reach(~(z => hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,z)),fuel,p))) : Array<A> & Array<A> & U32}:
  match fuel ok:
    case 0n _: {==}
    case 1n+f False{}:
      %Equal.sym(Bool,hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,p),False{},same) :
        {(a,b,x(p)) == (a,b,x(Bool.pick(Nat,_,R.reach(~(z => hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,z)),f,1n+p),p))) : Array<A> & Array<A> & U32}
      {==}
    case 1n+ +f True{}:
      +u = x(1n+p)
      +v = y(1n+p)
      +out = x(R.reach(~(z => hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,z)),f,1n+p))
      +q = hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,1n+p)
      %Equal.sym(Bool,hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,p),True{},same) :
        {T.snake(~A,~eq,f,T.probe(~A,~eq,a,b,rev,g,U32.add(x(p),1),U32.add(y(p),1)),rev,g,U32.add(x(p),1),U32.add(y(p),1)) ==
          (a,b,x(Bool.pick(Nat,_,R.reach(~(z => hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,z)),f,1n+p),p))) : Array<A> & Array<A> & U32}
      %Equal.sym(U32,U32.add(x(p),1),u,nx(p)) :
        {T.snake(~A,~eq,f,T.probe(~A,~eq,a,b,rev,g,_,U32.add(y(p),1)),rev,g,_,U32.add(y(p),1)) == (a,b,out) : Array<A> & Array<A> & U32}
      %Equal.sym(U32,U32.add(y(p),1),v,ny(p)) :
        {T.snake(~A,~eq,f,T.probe(~A,~eq,a,b,rev,g,u,_),rev,g,u,_) == (a,b,out) : Array<A> & Array<A> & U32}
      %Equal.sym(Array<A> & Array<A> & Bool,T.probe(~A,~eq,a,b,rev,g,u,v),(a,b,q),
        S.probe_at(~A,~eq,~at_a,~at_b,S.inside(g,u,v),a,b,rev,g,u,v,{==},look)) :
        {T.snake(~A,~eq,f,_,rev,g,u,v) == (a,b,out) : Array<A> & Array<A> & U32}
      packed(~A,~eq,~at_a,~at_b,~a,~b,~g,~rev,~x,~y,~nx,~ny,~look,f,q,1n+p,{==})

def slide(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,~a: Array<A>,~b: Array<A>,~g: T.Geo,~rev: Bool,
  ~x: Nat -> U32,~y: Nat -> U32,~nx: next_axis(~x),~ny: next_axis(~y),~look: S.Lookup(A,a,b,at_a,at_b,rev,g),+p: Nat) ->
  {T.slide(~A,~eq,a,b,rev,g,x(p),y(p)) ==
    (a,b,x(R.reach(~(z => hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,z)),U32.to_nat(T.geo.n(g)),p))) : Array<A> & Array<A> & U32}:
  +u = x(p)
  +v = y(p)
  +same = hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,p)
  +f = U32.to_nat(T.geo.n(g))
  +out = x(R.reach(~(z => hit(~A,~eq,~at_a,~at_b,~x,~y,rev,g,z)),f,p))
  %Equal.sym(Array<A> & Array<A> & Bool,T.probe(~A,~eq,a,b,rev,g,u,v),(a,b,same),
    S.probe_at(~A,~eq,~at_a,~at_b,S.inside(g,u,v),a,b,rev,g,u,v,{==},look)) :
    {T.snake(~A,~eq,f,_,rev,g,u,v) == (a,b,out) : Array<A> & Array<A> & U32}
  packed(~A,~eq,~at_a,~at_b,~a,~b,~g,~rev,~x,~y,~nx,~ny,~look,f,same,p,{==})
