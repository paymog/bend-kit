import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-proof.bend as F
import ./myers-packed-count-proof.bend as Count
import ./myers-row-diagonal-proof.bend as Diag
import ./myers-row-seed-proof.bend as Seed
import ./myers-row-slots-proof.bend as Slots
import ./myers-sweep-reach-proof.bend as Reach
import ./myers-sweep-replay-proof.bend as Sweep
import ./myers-sweep-room-proof.bend as Room
import ./myers-sweep-row-proof.bend as Row
import ./myers-wave-proof.bend as W
import ../collections/vec-list-model.bend as Vec
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bounds(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,d: Nat,i: Nat,+cap: Nat,
  +pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(Nat.add(d,i),U32.to_nat(T.geo.n(g))),cap)) ->
  Seed.Bounds(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i):
  match d i:
    case 1n+ +j 1n+ +k:
      +f = U32.to_nat(T.geo.n(g))
      +r = Nat.add(1n+j,1n+k)
      +le = N.le_add_right(1n+j,1n+k)
      +narrow = N.lt_of_le_of_lt(Nat.add(1n+j,f),Nat.add(r,f),cap,N.add_le_add_right(1n+j,r,f,le),fit)
      (Count.best(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,j,1n+k,cap,pow,Count.smaller(j,f,cap,narrow)),Count.best(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,1n+j,k,cap,pow,narrow))
    case 1n+_ 0n: Unit{}
    case 0n _: Unit{}

def put(+xs: C.Words(),+x: U32,+base: Nat,+d: Nat) -> C.Words(): Vec.write(U32,0,Slots.slot(base,d),xs,x)

def start(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+d: Nat,+i: Nat) -> U32:
  K.axis(U32.from_nat(d),F.seed(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i))

def end(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+d: Nat,+i: Nat) -> U32:
  K.axis(U32.from_nat(d),F.best(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i))

def exact(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+r: U32,+xs: C.Words(),+ys: C.Words(),+base: Nat,+d: Nat,+i: Nat,+cap: Nat,
  +sum: {U32.to_nat(r) == Nat.add(d,i) : Nat},center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,Nat.add(d,i)) : Nat},+pow: {cap == L.pow2(32n) : Nat},
  +edge: N.lt(1n+Nat.add(Nat.add(base,Nat.add(d,i)),Nat.add(d,i)),cap),+fit: N.lt(Nat.add(Nat.add(d,i),U32.to_nat(T.geo.n(g))),cap),
  +old: Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),g,xs,base,Nat.add(d,i))) ->
  {Sweep.cell(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,Room.diag(d,i),xs,ys) ==
    Sweep.Row{put(xs,end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i),base,d),
      W.hit(ys,g,r,Room.diag(d,i),rev,end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i),start(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i))} : Sweep.Row}:
  +k = Room.diag(d,i)
  +n = Nat.add(d,i)
  +f = U32.to_nat(T.geo.n(g))
  +p = Nat.add(Nat.add(base,n),n)
  +room = N.lt_of_lt_of_le(p,1n+p,cap,N.lt_succ_self(p),N.le_of_lt(1n+p,cap,edge))
  +twice = N.lt_of_le_of_lt(Nat.add(n,n),p,cap,N.add_le_add_right(n,Nat.add(base,n),n,N.le_add_left(n,base)),room)
  +at = Diag.position(g,base,d,i,cap,pow,center,room)
  +seed = Seed.seed(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},f,g,xs,base,r,d,i,cap,sum,pow,fit,twice,edge,at,old,
    bounds(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i,cap,pow,fit))
  +x = end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i)
  +s = start(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i)
  %at : {Sweep.cell(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,k,xs,ys) == Sweep.Row{Vec.write(U32,0,_,xs,x),W.hit(ys,g,r,k,rev,x,s)} : Sweep.Row}
  %seed : {Sweep.cell(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,k,xs,ys) == Sweep.Row{C.write(xs,C.at(g,k),x),W.hit(ys,g,r,k,rev,x,_)} : Sweep.Row}
  Reach.cell(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,d,i,k,xs,ys,{==},seed)

def entry(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+r: Nat,+d: Nat,+i: Nat,
  eqr: {r == Nat.add(d,i) : Nat}) ->
  {end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i) == Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),r,d) : U32}:
  +f = U32.to_nat(T.geo.n(g))
  +x = end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i)
  +same : {Nat.sub(r,d) == i : Nat} = (%Equal.sym(Nat,r,Nat.add(d,i),eqr) : {Nat.sub(_,d) == i : Nat}; N.add_sub_cancel_left(d,i))
  %Equal.sym(Nat,Nat.sub(r,d),i,same) : {x == K.axis(U32.from_nat(d),F.best(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},f,d,_)) : U32}
  {==}
