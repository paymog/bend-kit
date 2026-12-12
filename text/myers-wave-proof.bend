import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def hit(+xs: C.Words(),+g: T.Geo,+d: U32,+k: U32,+rev: Bool,+end: U32,+seed: U32) -> Maybe<&2,T.Pt>:
  Bool.pick(Maybe<&2,T.Pt>,C.on(rev,g,d,k),
    T.at.overlap(U32.is_le(T.geo.n(g),U32.add(end,C.read(xs,C.opposite(g,k)))),rev,g,k,end,seed),None{})

def step(~A: Data,~eq: A -> A -> Bool,~a: Array<A>,~b: Array<A>,+rev: Bool,+g: T.Geo,+d: U32,+k: U32,
  +depth: Nat,+xs: C.Words(),+ys: C.Words(),+end: U32,+width: N.lt(depth,32n),
  low: N.lt(U32.to_nat(C.left(g,k)),L.pow2(depth)),high: N.lt(U32.to_nat(C.right(g,k)),L.pow2(depth)),mid: N.lt(U32.to_nat(C.at(g,k)),L.pow2(depth)),
  room: {C.on(rev,g,d,k) == True{} : Bool} -> N.lt(U32.to_nat(C.opposite(g,k)),L.pow2(depth)),
  slide: {T.slide(~A,~eq,a,b,rev,g,C.start(xs,g,d,k),U32.sub(C.start(xs,g,d,k),k)) == (a,b,end) : Array<A> & Array<A> & U32}) ->
  {T.at(~A,~eq,rev,T.ctx.mk(~A,rev,a,b,C.array(depth,xs),C.array(depth,ys)),g,d,k) ==
    (T.ctx.mk(~A,rev,a,b,C.array(depth,C.write(xs,C.at(g,k),end)),C.array(depth,ys)),hit(ys,g,d,k,rev,end,C.start(xs,g,d,k))) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  +p = C.start(xs,g,d,k)
  +ys1 = C.write(xs,C.at(g,k),end)
  -v = C.array(depth,ys1)
  -w = C.array(depth,ys)
  %Equal.sym(T.Ctx<A> & Maybe<&2,T.Pt>,T.at(~A,~eq,rev,T.ctx.mk(~A,rev,a,b,C.array(depth,xs),w),g,d,k),
    T.at.chk(~A,C.on(rev,g,d,k),a,b,v,w,rev,g,k,end,p),C.cell(~A,~eq,~a,~b,~w,rev,g,d,k,depth,xs,end,width,low,high,mid,slide)) :
    {_ == (T.ctx.mk(~A,rev,a,b,v,w),hit(ys,g,d,k,rev,end,p)) : T.Ctx<A> & Maybe<&2,T.Pt>}
  C.check(~A,~a,~b,~v,C.on(rev,g,d,k),rev,g,k,end,p,depth,ys,width,room)
