import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-wave-proof.bend as W
import ./myers-snake-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Row is Data:
  Row{words: C.Words(),point: Maybe<&2,T.Pt>}

def materialize(~A: Data,a: Array<A>,b: Array<A>,+rev: Bool,+depth: Nat,+other: C.Words(),state: Row) -> T.Ctx<A> & Maybe<&2,T.Pt>:
  Row{xs,s} = state
  (T.ctx.mk(~A,rev,a,b,C.array(depth,xs),C.array(depth,other)),s)

def cell(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+d: U32,+k: U32,+xs: C.Words(),+ys: C.Words()) -> Row:
  +seed = C.start(xs,g,d,k)
  +end = S.loop(~E,~A,~eq,~ax,~bx,lookup_state,U32.to_nat(T.geo.n(g)),rev,g,seed,U32.sub(seed,k))
  Row{C.write(xs,C.at(g,k),end),W.hit(ys,g,d,k,rev,end,seed)}

def sweep(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,fuel: Nat,state: Row,+rev: Bool,+g: T.Geo,+d: U32,+k: U32,+ys: C.Words()) -> Row:
  match fuel state:
    case 0n r: r
    case 1n+_ Row{xs,Some{p}}: Row{xs,Some{p}}
    case 1n+p Row{xs,None{}}: sweep(~E,~A,~eq,~ax,~bx,lookup_state,p,cell(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,k,xs,ys),rev,g,d,U32.add(k,2),ys)

type Space<-rev: Bool,-g: T.Geo,-d: U32,-k: U32,-cap: Nat> is Type:
  Space{lo: N.lt(U32.to_nat(C.left(g,k)),cap),hi: N.lt(U32.to_nat(C.right(g,k)),cap),mid: N.lt(U32.to_nat(C.at(g,k)),cap),
    opposite: {C.on(rev,g,d,k) == True{} : Bool} -> N.lt(U32.to_nat(C.opposite(g,k)),cap)}

def Cells(+rev: Bool,+g: T.Geo,+d: U32,+k: U32,+cap: Nat,fuel: Nat) -> Type:
  match fuel:
    case 0n: Unit
    case 1n+tail: Space<rev,g,d,k,cap> & Cells(rev,g,d,U32.add(k,2),cap,tail)

def replay_cell(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+rev: Bool,+g: T.Geo,
  +look: S.Lookup(E,A,a,b,ax,bx,lookup_state,rev,g),+depth: Nat,+cap: Nat,+d: U32,+k: U32,+xs: C.Words(),+ys: C.Words(),width: N.lt(depth,32n),
  +power: {cap == L.pow2(depth) : Nat},room: Space<rev,g,d,k,cap>) ->
  {T.at(~A,~eq,rev,T.ctx.mk(~A,rev,a,b,C.array(depth,xs),C.array(depth,ys)),g,d,k) ==
    materialize(~A,a,b,rev,depth,ys,cell(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,k,xs,ys)) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  Space{lo,hi,mid,opp} = room
  +seed = C.start(xs,g,d,k)
  +end = S.loop(~E,~A,~eq,~ax,~bx,lookup_state,U32.to_nat(T.geo.n(g)),rev,g,seed,U32.sub(seed,k))
  W.step(~A,~eq,~a,~b,rev,g,d,k,depth,xs,ys,end,width,
    (%power : N.lt(U32.to_nat(C.left(g,k)),_); lo),(%power : N.lt(U32.to_nat(C.right(g,k)),_); hi),(%power : N.lt(U32.to_nat(C.at(g,k)),_); mid),
    hit => (%power : N.lt(U32.to_nat(C.opposite(g,k)),_); opp(hit)),
    S.slide(~E,~A,~eq,~ax,~bx,lookup_state,a,b,rev,g,look,seed,U32.sub(seed,k)))

def replay(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+rev: Bool,+g: T.Geo,
  +look: S.Lookup(E,A,a,b,ax,bx,lookup_state,rev,g),fuel: Nat,+state: Row,+depth: Nat,+cap: Nat,+d: U32,+k: U32,+ys: C.Words(),+width: N.lt(depth,32n),
  +power: {cap == L.pow2(depth) : Nat},rooms: Cells(rev,g,d,k,cap,fuel)) ->
  {T.sweep(~A,~eq,fuel,materialize(~A,a,b,rev,depth,ys,state),rev,g,d,k) ==
    materialize(~A,a,b,rev,depth,ys,sweep(~E,~A,~eq,~ax,~bx,lookup_state,fuel,state,rev,g,d,k,ys)) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  match fuel state:
    case 0n Row{_,_}: {==}
    case 1n+_ Row{_,Some{_}}: {==}
    case 1n+ +f Row{+xs,None{}}:
      (head,tail) = rooms
      -ctx = T.ctx.mk(~A,rev,a,b,C.array(depth,xs),C.array(depth,ys))
      +next = cell(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,k,xs,ys)
      -actual = T.at(~A,~eq,rev,ctx,g,d,k)
      +j = U32.add(k,2)
      %Equal.sym(T.Ctx<A> & Maybe<&2,T.Pt>,actual,materialize(~A,a,b,rev,depth,ys,next),
        replay_cell(~E,~A,~eq,~ax,~bx,lookup_state,a,b,rev,g,look,depth,cap,d,k,xs,ys,width,power,head)) :
        {T.sweep(~A,~eq,f,_,rev,g,d,j) == materialize(~A,a,b,rev,depth,ys,sweep(~E,~A,~eq,~ax,~bx,lookup_state,f,next,rev,g,d,j,ys)) : T.Ctx<A> & Maybe<&2,T.Pt>}
      replay(~E,~A,~eq,~ax,~bx,lookup_state,a,b,rev,g,look,f,next,depth,cap,d,j,ys,width,power,tail)
