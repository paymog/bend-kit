import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-snake-proof.bend as S
import ./myers-sweep-replay-proof.bend as R
import ./myers-round-replay-proof.bend as Round
import ../collections/vec-array-proof.bend as V
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Spaces(+g: T.Geo,+d: U32,+cap: Nat,fuel: Nat) -> Type:
  match fuel:
    case 0n: Unit
    case 1n+p: R.Cells(False{},g,d,Round.first(d),cap,Round.width(d)) &
      (R.Cells(True{},g,d,Round.first(d),cap,Round.width(d)) & Spaces(g,U32.add(d,1),cap,p))

def middle(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,fuel: Nat,s: Round.State,+g: T.Geo,+d: U32) -> Round.State:
  match fuel s:
    case 0n r: r
    case 1n+_ Round.State{a,b,Some{p}}: Round.State{a,b,Some{p}}
    case 1n+p Round.State{a,b,None{}}: middle(~E,~A,~eq,~ax,~bx,lookup_state,p,Round.round(~E,~A,~eq,~ax,~bx,lookup_state,g,d,a,b),g,U32.add(d,1))

def replay(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,
  +fl: S.Lookup(E,A,a,b,ax,bx,lookup_state,False{},g),+bl: S.Lookup(E,A,a,b,ax,bx,lookup_state,True{},g),fuel: Nat,+s: Round.State,+depth: Nat,+cap: Nat,+d: U32,
  +wd: N.lt(depth,32n),+pow: {cap == L.pow2(depth) : Nat},rooms: Spaces(g,d,cap,fuel)) ->
  {T.middle.go(~A,~eq,fuel,Round.view(~A,a,b,depth,s),g,d) ==
    Round.view(~A,a,b,depth,middle(~E,~A,~eq,~ax,~bx,lookup_state,fuel,s,g,d)) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  match fuel s:
    case 0n Round.State{_,_,_}: {==}
    case 1n+_ Round.State{_,_,Some{_}}: {==}
    case 1n+ +f Round.State{+vf,+vr,None{}}:
      (fs,tail) = rooms
      (bs,rest) = tail
      +step = Round.round(~E,~A,~eq,~ax,~bx,lookup_state,g,d,vf,vr)
      +j = U32.add(d,1)
      -actual = T.round(~A,~eq,T.Ctx{a,b,C.array(depth,vf),C.array(depth,vr)},g,d)
      -modeled = Round.view(~A,a,b,depth,step)
      %Equal.sym(T.Ctx<A> & Maybe<&2,T.Pt>,actual,modeled,Round.replay(~E,~A,~eq,~ax,~bx,lookup_state,a,b,g,fl,bl,depth,cap,d,vf,vr,wd,pow,fs,bs)) :
        {T.middle.go(~A,~eq,f,_,g,j) == Round.view(~A,a,b,depth,middle(~E,~A,~eq,~ax,~bx,lookup_state,f,step,g,j)) : T.Ctx<A> & Maybe<&2,T.Pt>}
      replay(~E,~A,~eq,~ax,~bx,lookup_state,a,b,g,fl,bl,f,step,depth,cap,j,wd,pow,rest)

def radius_count(+g: T.Geo) -> Nat: U32.to_nat(U32.add(U32.add(T.geo.n(g),T.geo.m(g)),1))
def sentinel(+g: T.Geo) -> U32: U32.add(T.geo.off(g),1)
def start(+g: T.Geo,+forward: C.Words(),+reverse: C.Words()) -> Round.State:
  +j = sentinel(g)
  Round.State{C.write(forward,j,0),C.write(reverse,j,0),None{}}

def exact(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,
  +fl: S.Lookup(E,A,a,b,ax,bx,lookup_state,False{},g),+bl: S.Lookup(E,A,a,b,ax,bx,lookup_state,True{},g),+depth: Nat,+cap: Nat,+vf: C.Words(),+vr: C.Words(),
  +wd: N.lt(depth,32n),pow: {cap == L.pow2(depth) : Nat},+room: N.lt(U32.to_nat(sentinel(g)),L.pow2(depth)),rooms: Spaces(g,0,cap,radius_count(g))) ->
  {T.middle(~A,~eq,T.Ctx{a,b,C.array(depth,vf),C.array(depth,vr)},g) ==
    Round.view(~A,a,b,depth,middle(~E,~A,~eq,~ax,~bx,lookup_state,radius_count(g),start(g,vf,vr),g,0)) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  +j = sentinel(g)
  +f = radius_count(g)
  +v = start(g,vf,vr)
  -z = Round.view(~A,a,b,depth,middle(~E,~A,~eq,~ax,~bx,lookup_state,f,v,g,0))
  %Equal.sym(Array<U32>,Array.set(U32,C.array(depth,vf),j,0),C.array(depth,C.write(vf,j,0)),V.set(U32,depth,0,vf,j,0,wd,room)) :
    {T.middle.go(~A,~eq,f,(T.Ctx{a,b,_,Array.set(U32,C.array(depth,vr),j,0)},None{}),g,0) == z : T.Ctx<A> & Maybe<&2,T.Pt>}
  %Equal.sym(Array<U32>,Array.set(U32,C.array(depth,vr),j,0),C.array(depth,C.write(vr,j,0)),V.set(U32,depth,0,vr,j,0,wd,room)) :
    {T.middle.go(~A,~eq,f,(T.Ctx{a,b,C.array(depth,C.write(vf,j,0)),_},None{}),g,0) == z : T.Ctx<A> & Maybe<&2,T.Pt>}
  replay(~E,~A,~eq,~ax,~bx,lookup_state,a,b,g,fl,bl,f,v,depth,cap,0,wd,pow,rooms)
