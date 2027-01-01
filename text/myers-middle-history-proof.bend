import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-frontier-radius-proof.bend as Radius
import ./myers-frontier-search-proof.bend as Search
import ./myers-middle-replay-proof.bend as M
import ./myers-middle-room-proof.bend as Room
import ./myers-round-replay-proof.bend as Round
import ./myers-snake-proof.bend as S
import ../collections/vec-list-model.bend as V
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def add_zero(+x: U32,+cap: Nat,pow: {cap == L.pow2(32n) : Nat},fit: N.lt(U32.to_nat(x),cap)) -> {U32.add(x,0) == x : U32}:
  +n = U32.to_nat(x)
  +z = N.add_zero(n)
  L.u32_to_nat_inj(U32.add(x,0),x,Equal.trans(Nat,U32.to_nat(U32.add(x,0)),Nat.add(n,0n),n,
    K.axis_value(x,0n,n,cap,{==},pow,(%Equal.sym(Nat,Nat.add(n,0n),n,z) : N.lt(_,cap); fit)),z))

def zero_written(+g: T.Geo,+words: C.Words(),+cap: Nat,pow: {cap == L.pow2(32n) : Nat},fit: N.lt(U32.to_nat(T.geo.off(g)),cap)) ->
  {C.read(C.write(words,M.sentinel(g),0),C.right(g,0)) == 0 : U32}:
  +i = U32.to_nat(M.sentinel(g))
  +off = T.geo.off(g)
  %Equal.sym(U32,U32.add(off,0),off,add_zero(off,cap,pow,fit)) : {C.read(C.write(words,M.sentinel(g),0),U32.add(_,1)) == 0 : U32}
  %Equal.sym(U32,V.at(U32,0,V.write(U32,0,i,words,0),i),Bool.pick(U32,Nat.is_eq(i,i),0,V.at(U32,0,words,i)),C.lookup(i,i,words,0)) : {_ == 0 : U32}
  %Equal.sym(Bool,Nat.is_eq(i,i),True{},N.is_eq_refl(i)) : {Bool.pick(U32,_,0,V.at(U32,0,words,i)) == 0 : U32}
  {==}

def track(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+slack: Nat,+vf: C.Words(),+vb: C.Words(),+machine: Nat,
  +power: {machine == L.pow2(32n) : Nat},+fit: N.lt(U32.to_nat(T.geo.off(g)),machine),limits: Radius.Limits<g,0,M.radius_count(g),slack,machine>) ->
  Search.History<(r => base => f => b => out => Search.Evidence(~E,~A,~eq,~ax,~bx,lookup_state,g,r,base,f,b,out)),M.radius_count(g),slack,0,
    C.write(vf,M.sentinel(g),0),C.write(vb,M.sentinel(g),0),M.middle(~E,~A,~eq,~ax,~bx,lookup_state,M.radius_count(g),M.start(g,vf,vb),g,0)>:
  Search.trace(~E,~A,~eq,~ax,~bx,lookup_state,g,M.radius_count(g),slack,0,C.write(vf,M.sentinel(g),0),C.write(vb,M.sentinel(g),0),machine,power,limits,
    zero_written(g,vf,machine,power,fit),zero_written(g,vb,machine,power,fit))

def exact(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,
  +fl: S.Lookup(E,A,a,b,ax,bx,lookup_state,False{},g),+bl: S.Lookup(E,A,a,b,ax,bx,lookup_state,True{},g),+depth: Nat,+limit: Nat,+slack: Nat,+vf: C.Words(),+vb: C.Words(),+machine: Nat,
  width: N.lt(depth,32n),slots_pow: {limit == L.pow2(depth) : Nat},+power: {machine == L.pow2(32n) : Nat},+within: N.le(limit,machine),
  +edge: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),M.radius_count(g)),limit),sentinel: N.lt(U32.to_nat(M.sentinel(g)),L.pow2(depth)),
  +centre: {U32.to_nat(T.geo.off(g)) == Nat.add(Nat.add(M.radius_count(g),slack),0n) : Nat},old_fit: N.le(U32.to_nat(T.geo.n(g)),U32.to_nat(T.geo.off(g)))) ->
  {T.middle(~A,~eq,T.Ctx{a,b,C.array(depth,vf),C.array(depth,vb)},g) ==
    Round.view(~A,a,b,depth,M.middle(~E,~A,~eq,~ax,~bx,lookup_state,M.radius_count(g),M.start(g,vf,vb),g,0)) : T.Ctx<A> & Maybe<&2,T.Pt>} &
  Search.History<(r => base => f => b0 => out => Search.Evidence(~E,~A,~eq,~ax,~bx,lookup_state,g,r,base,f,b0,out)),M.radius_count(g),slack,0,
    C.write(vf,M.sentinel(g),0),C.write(vb,M.sentinel(g),0),M.middle(~E,~A,~eq,~ax,~bx,lookup_state,M.radius_count(g),M.start(g,vf,vb),g,0)>:
  +n = M.radius_count(g)
  +off = U32.to_nat(T.geo.off(g))
  +positions : N.le(n,off) = (%Equal.sym(Nat,off,Nat.add(Nat.add(n,slack),0n),centre) : N.le(n,_);
    %Equal.sym(Nat,Nat.add(Nat.add(n,slack),0n),Nat.add(n,slack),N.add_zero(Nat.add(n,slack))) : N.le(n,_); N.le_add_right(n,slack))
  (M.exact(~E,~A,~eq,~ax,~bx,lookup_state,a,b,g,fl,bl,depth,limit,vf,vb,width,slots_pow,sentinel,
    Room.slots(n,g,0,limit,machine,power,within,positions,edge)),track(~E,~A,~eq,~ax,~bx,lookup_state,g,slack,vf,vb,machine,power,
    N.lt_of_le_of_lt(off,Nat.add(off,n),machine,N.le_add_right(off,n),N.lt_of_lt_of_le(Nat.add(off,n),limit,machine,edge,within)),
    Radius.Limit{centre,N.lt_of_lt_of_le(Nat.add(off,n),limit,machine,edge,within),old_fit}))
