import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-cell-proof.bend as Cell
import ./myers-row-seed-proof.bend as Seed
import ./myers-sweep-index-proof.bend as Index
import ./myers-sweep-replay-proof.bend as Sweep
import ./myers-sweep-room-proof.bend as Room
import ./myers-sweep-row-proof.bend as Row
import ./myers-wave-proof.bend as W
import ./myers-middle-room-proof.bend as MiddleRoom
import ./myers-round-replay-proof.bend as Round
import ../lemmas/perfect.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def point(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+r: U32,+ys: C.Words(),+d: Nat,+i: Nat) -> Maybe<&2,T.Pt>:
  W.hit(ys,g,r,Room.diag(d,i),rev,Cell.end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i),Cell.start(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i))

def Misses(-at: Nat -> Nat -> Maybe<&2,T.Pt>,+d: Nat,i: Nat) -> Data:
  match i:
    case 0n: {at(d,0n) == None{} : Maybe<&2,T.Pt>}
    case 1n+k: +Sigma<{at(d,1n+k) == None{} : Maybe<&2,T.Pt>},_ => Misses(at,1n+d,k)>

type Scan<-at: Nat -> Nat -> Maybe<&2,T.Pt>,-eval: Nat -> U32,-base: Nat,-r: Nat,-d: Nat,-i: Nat,-out: Sweep.Row> is Data:
  RowDone{xs: C.Words(),exact: {out == Sweep.Row{xs,None{}} : Sweep.Row},cells: Row.Entries(xs,base,1n+r,eval),no: Misses(at,d,i)}
  RowHit{xs: C.Words(),p: T.Pt,u: Nat,v: Nat,radius: {Nat.add(u,v) == r : Nat},hit: {at(u,v) == Some{p} : Maybe<&2,T.Pt>},exact: {out == Sweep.Row{xs,Some{p}} : Sweep.Row}}

def prepend(-at: Nat -> Nat -> Maybe<&2,T.Pt>,-eval: Nat -> U32,+base: Nat,+r: Nat,+d: Nat,+i: Nat,+out: Sweep.Row,
  no: {at(d,1n+i) == None{} : Maybe<&2,T.Pt>},proof: Scan<at,eval,base,r,1n+d,i,out>) -> Scan<at,eval,base,r,d,1n+i,out>:
  match proof:
    case RowDone{xs,e,cells,rest}: RowDone{xs,e,cells,(no,rest)}
    case RowHit{xs,p,u,v,radius,found,e}: RowHit{xs,p,u,v,radius,found,e}

def last(-at: Nat -> Nat -> Maybe<&2,T.Pt>,-eval: Nat -> U32,+base: Nat,+r: Nat,+d: Nat,+xs: C.Words(),p: Maybe<&2,T.Pt>,
  sum: {r == Nat.add(d,0n) : Nat},e: {at(d,0n) == p : Maybe<&2,T.Pt>},cells: Row.Entries(xs,base,1n+d,eval)) ->
  Scan<at,eval,base,r,d,0n,Sweep.Row{xs,p}>:
  match p:
    case None{}:
      +rd = Equal.trans(Nat,r,Nat.add(d,0n),d,sum,N.add_zero(d))
      RowDone{xs,{==},(%Equal.sym(Nat,r,d,rd) : Row.Entries(xs,base,1n+_,eval); cells),e}
    case Some{p0}: RowHit{xs,p0,d,0n,Equal.sym(Nat,r,Nat.add(d,0n),sum),e,{==}}

def advance(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+r: U32,+ys: C.Words(),+base: Nat,+d: Nat,+i: Nat,+xs: C.Words(),p: Maybe<&2,T.Pt>,
  sum: {U32.to_nat(r) == Nat.add(d,1n+i) : Nat},hit: {point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,d,1n+i) == p : Maybe<&2,T.Pt>},
  next: Scan<(u => v => point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,u,v)),(u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),U32.to_nat(r),u)),base,U32.to_nat(r),1n+d,i,
    Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,1n+i,Sweep.Row{xs,None{}},rev,g,r,Room.diag(1n+d,i),ys)>) ->
  Scan<(u => v => point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,u,v)),(u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),U32.to_nat(r),u)),base,U32.to_nat(r),d,1n+i,
    Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,1n+i,Sweep.Row{xs,p},rev,g,r,U32.add(Room.diag(d,1n+i),2),ys)>:
  match p:
    case Some{p0}: RowHit{xs,p0,d,1n+i,Equal.sym(Nat,U32.to_nat(r),Nat.add(d,1n+i),sum),hit,{==}}
    case None{}:
      %Equal.sym(U32,U32.add(Room.diag(d,1n+i),2),Room.diag(1n+d,i),Index.advance(d,i)) :
        Scan<(u => v => point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,u,v)),(u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),U32.to_nat(r),u)),base,U32.to_nat(r),d,1n+i,
          Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,1n+i,Sweep.Row{xs,None{}},rev,g,r,_,ys)>
      prepend((u => v => point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,u,v)),(u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),U32.to_nat(r),u)),base,U32.to_nat(r),d,i,
        Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,1n+i,Sweep.Row{xs,None{}},rev,g,r,Room.diag(1n+d,i),ys),hit,next)

def keep(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+base: Nat,+d: Nat,+i: Nat,+xs: C.Words(),+x: U32,
  old: Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),g,xs,base,Nat.add(d,1n+i))) ->
  Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),g,Cell.put(xs,x,base,d),base,Nat.add(1n+d,i)):
  +f = U32.to_nat(T.geo.n(g))
  +r0 = Nat.add(d,i)
  Row.preserve(xs,base,d,1n+r0,x,(u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},f,r0,u)),
    (%N.add_succ(d,i) : Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},f,g,xs,base,_); old))

def scan(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+r: U32,+ys: C.Words(),+base: Nat,i: Nat,+d: Nat,+xs: C.Words(),+cap: Nat,
  +sum: {U32.to_nat(r) == Nat.add(d,i) : Nat},+center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,Nat.add(d,i)) : Nat},+pow: {cap == L.pow2(32n) : Nat},
  +edge: N.lt(1n+Nat.add(Nat.add(base,Nat.add(d,i)),Nat.add(d,i)),cap),+fit: N.lt(Nat.add(Nat.add(d,i),U32.to_nat(T.geo.n(g))),cap),
  +old: Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),g,xs,base,Nat.add(d,i)),
  prior: Row.Entries(xs,base,d,u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),U32.to_nat(r),u))) ->
  Scan<(u => v => point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,u,v)),(u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),U32.to_nat(r),u)),base,U32.to_nat(r),d,i,
    Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,1n+i,Sweep.Row{xs,None{}},rev,g,r,Room.diag(d,i),ys)>:
  match i:
    case 0n:
      -at : Nat -> Nat -> Maybe<&2,T.Pt> = u => v => point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,u,v)
      -eval : Nat -> U32 = u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),U32.to_nat(r),u)
      +x = Cell.end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,0n)
      +p = point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,d,0n)
      +out = Cell.put(xs,x,base,d)
      +e = Cell.exact(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,xs,ys,base,d,0n,cap,sum,center,pow,edge,fit,old)
      %Equal.sym(Sweep.Row,Sweep.cell(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,Room.diag(d,0n),xs,ys),Sweep.Row{out,p},e) :
        Scan<at,eval,base,U32.to_nat(r),d,0n,_>
      last(at,eval,base,U32.to_nat(r),d,out,p,sum,{==},Row.add(xs,base,d,x,eval,prior,Cell.entry(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,U32.to_nat(r),d,0n,sum)))
    case 1n+ +j:
      +f = U32.to_nat(T.geo.n(g))
      -at : Nat -> Nat -> Maybe<&2,T.Pt> = u => v => point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,u,v)
      -eval : Nat -> U32 = u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},f,U32.to_nat(r),u)
      +k = Room.diag(d,1n+j)
      +x = Cell.end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,1n+j)
      +p = point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,d,1n+j)
      +out = Cell.put(xs,x,base,d)
      +e = Cell.exact(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,xs,ys,base,d,1n+j,cap,sum,center,pow,edge,fit,old)
      +shift = Room.advance_sum(d,j)
      %Equal.sym(Sweep.Row,Sweep.cell(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,k,xs,ys),Sweep.Row{out,p},e) :
        Scan<at,eval,base,U32.to_nat(r),d,1n+j,Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,1n+j,_,rev,g,r,U32.add(k,2),ys)>
      advance(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,base,d,j,out,p,sum,{==},
        scan(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,base,j,1n+d,out,cap,
          (%shift : {U32.to_nat(r) == _ : Nat}; sum),
          (%shift : {U32.to_nat(T.geo.off(g)) == Nat.add(base,_) : Nat}; center),pow,
          (%shift : N.lt(1n+Nat.add(Nat.add(base,_),_),cap); edge),
          (%shift : N.lt(Nat.add(_,f),cap); fit),keep(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,base,d,j,xs,x,old),
          Row.add(xs,base,d,x,eval,prior,Cell.entry(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,U32.to_nat(r),d,1n+j,sum))))

def full(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+r: U32,+ys: C.Words(),+base: Nat,+xs: C.Words(),+cap: Nat,
  center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},+pow: {cap == L.pow2(32n) : Nat},
  +edge: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),fit: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(T.geo.n(g))),cap),
  old: Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),g,xs,base,U32.to_nat(r))) ->
  Scan<(u => v => point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,u,v)),(u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),U32.to_nat(r),u)),base,U32.to_nat(r),0n,U32.to_nat(r),
    Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,Round.width(r),Sweep.Row{xs,None{}},rev,g,r,Round.first(r),ys)>:
  +n = U32.to_nat(r)
  -at : Nat -> Nat -> Maybe<&2,T.Pt> = u => v => point(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,u,v)
  -eval : Nat -> U32 = u => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),n,u)
  +p = Nat.add(Nat.add(base,n),n)
  +room = N.lt_of_le_of_lt(1n+n,1n+p,cap,N.succ_le_succ(n,p,N.le_add_left(n,Nat.add(base,n))),edge)
  %Equal.sym(Nat,Round.width(r),1n+n,MiddleRoom.successor(r,cap,pow,room)) :
    Scan<at,eval,base,n,0n,n,Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,_,Sweep.Row{xs,None{}},rev,g,r,Round.first(r),ys)>
  %L.u32_from_to_nat(r) : Scan<at,eval,base,n,0n,n,Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,1n+n,Sweep.Row{xs,None{}},rev,g,r,U32.sub(0,_),ys)>
  scan(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,ys,base,n,0n,xs,cap,{==},center,pow,edge,fit,old,Unit{})

def missed(-at: Nat -> Nat -> Maybe<&2,T.Pt>,i: Nat,+d: Nat,j: Nat,le: N.le(j,i),proof: Misses(at,d,i)) ->
  {at(Nat.add(d,j),Nat.sub(i,j)) == None{} : Maybe<&2,T.Pt>}:
  match i j:
    case 0n 0n:
      %Equal.sym(Nat,Nat.add(d,0n),d,N.add_zero(d)) : {at(_,0n) == None{} : Maybe<&2,T.Pt>}
      proof
    case 0n 1n+ +k: Empty.absurd({at(Nat.add(d,1n+k),0n) == None{} : Maybe<&2,T.Pt>},P.ft(le))
    case 1n+ +k 0n:
      (head,_) = proof
      %Equal.sym(Nat,Nat.add(d,0n),d,N.add_zero(d)) : {at(_,1n+k) == None{} : Maybe<&2,T.Pt>}
      head
    case 1n+ +k 1n+ +l:
      (_,tail) = proof
      %Equal.sym(Nat,Nat.add(d,1n+l),Nat.add(1n+d,l),N.add_succ(d,l)) : {at(_,Nat.sub(k,l)) == None{} : Maybe<&2,T.Pt>}
      missed(at,k,1n+d,l,N.le_of_succ_le_succ(l,k,le),tail)
