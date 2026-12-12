import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-round-proof.bend as F
import ./myers-middle-room-proof.bend as Room
import ./myers-row-seed-proof.bend as Seed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def next_ready(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,+rev: Bool,+base: Nat,+xs: C.Words(),
  e: {U32.to_nat(U32.add(r,1)) == 1n+U32.to_nat(r) : Nat},
  current: F.Current((dir => d => F.eval(~E,~A,~eq,~ax,~bx,lookup_state,g,r,dir,d)),rev,xs,1n+base,U32.to_nat(r))) ->
  Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),g,xs,base,U32.to_nat(U32.add(r,1))):
  %Equal.sym(Nat,U32.to_nat(U32.add(r,1)),1n+U32.to_nat(r),e) : Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),g,xs,base,_)
  current

type Limits<-g: T.Geo,-r: U32,-fuel: Nat,-slack: Nat,-cap: Nat> is Data:
  Limit{center: {U32.to_nat(T.geo.off(g)) == Nat.add(Nat.add(fuel,slack),U32.to_nat(r)) : Nat},
    slots: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),Nat.add(U32.to_nat(r),fuel)),cap),old: N.le(U32.to_nat(T.geo.n(g)),U32.to_nat(T.geo.off(g)))}

type RoundLimits<-g: T.Geo,-r: U32,-fuel: Nat,-slack: Nat,-cap: Nat> is Data:
  Bounds{center: {U32.to_nat(T.geo.off(g)) == Nat.add(1n+Nat.add(fuel,slack),U32.to_nat(r)) : Nat},
    slots: N.lt(1n+Nat.add(Nat.add(1n+Nat.add(fuel,slack),U32.to_nat(r)),U32.to_nat(r)),cap),
    packed: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(T.geo.n(g))),cap),
    size: {U32.to_nat(U32.add(r,1)) == 1n+U32.to_nat(r) : Nat},next: Limits<g,U32.add(r,1),fuel,slack,cap>}

def shifted(+g: T.Geo,+r: U32,+fuel: Nat,+slack: Nat,+cap: Nat,
  +e: {U32.to_nat(U32.add(r,1)) == 1n+U32.to_nat(r) : Nat},
  center: {U32.to_nat(T.geo.off(g)) == 1n+Nat.add(Nat.add(fuel,slack),U32.to_nat(r)) : Nat},
  slots: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),Nat.add(U32.to_nat(r),1n+fuel)),cap),old: N.le(U32.to_nat(T.geo.n(g)),U32.to_nat(T.geo.off(g)))) ->
  Limits<g,U32.add(r,1),fuel,slack,cap>:
  +u = U32.to_nat(r)
  +off = U32.to_nat(T.geo.off(g))
  +base = Nat.add(fuel,slack)
  Limit{(%Equal.sym(Nat,U32.to_nat(U32.add(r,1)),1n+u,e) : {off == Nat.add(base,_) : Nat}; %Equal.sym(Nat,Nat.add(base,1n+u),1n+Nat.add(base,u),N.add_succ(base,u)) : {off == _ : Nat}; center),
    (%Equal.sym(Nat,U32.to_nat(U32.add(r,1)),1n+u,e) : N.lt(Nat.add(off,Nat.add(_,fuel)),cap);
     %N.add_succ(u,fuel) : N.lt(Nat.add(off,_),cap); slots),old}

def step(+g: T.Geo,+r: U32,+fuel: Nat,+slack: Nat,+cap: Nat,pow: {cap == L.pow2(32n) : Nat},limits: Limits<g,r,1n+fuel,slack,cap>) ->
  RoundLimits<g,r,fuel,slack,cap>:
  Limit{+center,+slots,+old} = limits
  +u = U32.to_nat(r)
  +off = U32.to_nat(T.geo.off(g))
  +n = U32.to_nat(T.geo.n(g))
  +last = Nat.add(u,1n+fuel)
  +one = Nat.add(off,1n+u)
  +le : N.le(1n+u,last) = (%Room.step_edge(u,fuel) : N.le(1n+u,_); N.succ_le_succ(u,Nat.add(u,fuel),N.le_add_right(u,fuel)))
  +limit = N.lt_of_le_of_lt(one,Nat.add(off,last),cap,N.add_le_add_left(1n+u,last,off,le),slots)
  +edge : N.lt(1n+Nat.add(off,u),cap) = (%N.add_succ(off,u) : N.lt(_,cap); limit)
  +between = N.lt_of_le_of_lt(Nat.add(off,u),one,cap,(%Room.step_edge(off,u) : N.le(Nat.add(off,u),_); N.le_of_lt(Nat.add(off,u),1n+Nat.add(off,u),N.lt_succ_self(Nat.add(off,u)))),limit)
  +packed : N.lt(Nat.add(u,n),cap) = N.lt_of_le_of_lt(Nat.add(u,n),Nat.add(off,u),cap,
    (%N.add_comm(u,off) : N.le(Nat.add(u,n),_); N.add_le_add_left(n,off,u,old)),between)
  +size = Room.successor(r,cap,pow,N.lt_of_le_of_lt(1n+u,one,cap,N.le_add_left(1n+u,off),limit))
  Bounds{center,(%center : N.lt(1n+Nat.add(_,u),cap); edge),packed,size,shifted(g,r,fuel,slack,cap,size,center,slots,old)}
