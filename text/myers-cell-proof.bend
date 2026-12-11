import Base
import ./text.bend as T
import ../collections/vec-list-model.bend as M
import ../collections/vec-array-proof.bend as V
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Words() -> Data: List<&2,U32>
def at(+g: T.Geo,+k: U32) -> U32: U32.add(T.geo.off(g),k)
def left(+g: T.Geo,+k: U32) -> U32: U32.sub(at(g,k),1)
def right(+g: T.Geo,+k: U32) -> U32: U32.add(at(g,k),1)
def read(+xs: Words(),+i: U32) -> U32: M.at(U32,0,xs,U32.to_nat(i))
def write(+xs: Words(),+i: U32,+x: U32) -> Words(): M.write(U32,0,U32.to_nat(i),xs,x)
def array(+depth: Nat,+xs: Words()) -> Array<U32>: M.build(U32,depth,0,xs)

def choose(+lo: U32,+hi: U32,+d: U32,+k: U32) -> U32:
  Bool.pick(U32,Bool.or(U32.is_eq(k,U32.sub(0,d)),Bool.and(U32.is_ne(k,d),U32.is_lt(lo,hi))),hi,U32.add(lo,1))

def start(+xs: Words(),+g: T.Geo,+d: U32,+k: U32) -> U32:
  choose(read(xs,left(g,k)),read(xs,right(g,k)),d,k)

def on(+rev: Bool,+g: T.Geo,+d: U32,+k: U32) -> Bool:
  +delta = U32.sub(T.geo.n(g),T.geo.m(g))
  +odd = U32.is_eq(U32.and(delta,1),1)
  Bool.pick(Bool,rev,
    Bool.and(Bool.not(odd),U32.is_le((k - delta + d : U32),(d + d : U32))),
    Bool.and(Bool.and(odd,U32.is_ne(d,0)),U32.is_le((k - delta + d - 1 : U32),(d + d - 2 : U32))))

def in_ctx(~A: Data,~eq: A -> A -> Bool,~a: Array<A>,~b: Array<A>,~v: Array<U32>,~w: Array<U32>,rev: Bool,+g: T.Geo,+d: U32,+k: U32) ->
  {T.at(~A,~eq,rev,T.ctx.mk(~A,rev,a,b,v,w),g,d,k) ==
    T.at.lo(~A,~eq,Array.get(U32,v,left(g,k)),a,b,w,rev,g,d,k) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  match rev:
    case False{}: {==}
    case True{}: {==}

def cell(~A: Data,~eq: A -> A -> Bool,~a: Array<A>,~b: Array<A>,~w: Array<U32>,+rev: Bool,+g: T.Geo,+d: U32,+k: U32,
  +depth: Nat,+xs: Words(),+end: U32,+width: N.lt(depth,32n),
  low: N.lt(U32.to_nat(left(g,k)),L.pow2(depth)),high: N.lt(U32.to_nat(right(g,k)),L.pow2(depth)),mid: N.lt(U32.to_nat(at(g,k)),L.pow2(depth)),
  slide: {T.slide(~A,~eq,a,b,rev,g,start(xs,g,d,k),U32.sub(start(xs,g,d,k),k)) == (a,b,end) : Array<A> & Array<A> & U32}) ->
  {T.at(~A,~eq,rev,T.ctx.mk(~A,rev,a,b,array(depth,xs),w),g,d,k) ==
    T.at.chk(~A,on(rev,g,d,k),a,b,array(depth,write(xs,at(g,k),end)),w,rev,g,k,end,start(xs,g,d,k)) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  +i = left(g,k)
  +j = right(g,k)
  +l = read(xs,i)
  +h = read(xs,j)
  +p = start(xs,g,d,k)
  result = T.at.chk(~A,on(rev,g,d,k),a,b,array(depth,write(xs,at(g,k),end)),w,rev,g,k,end,p)
  %Equal.sym(T.Ctx<A> & Maybe<&2,T.Pt>,T.at(~A,~eq,rev,T.ctx.mk(~A,rev,a,b,array(depth,xs),w),g,d,k),
    T.at.lo(~A,~eq,Array.get(U32,array(depth,xs),i),a,b,w,rev,g,d,k),in_ctx(~A,~eq,~a,~b,~(array(depth,xs)),~w,rev,g,d,k)) : {_ == result : T.Ctx<A> & Maybe<&2,T.Pt>}
  %Equal.sym(Array<U32> & U32,Array.get(U32,array(depth,xs),i),(array(depth,xs),l),V.get(U32,depth,0,xs,i,width,low)) :
    {T.at.lo(~A,~eq,_,a,b,w,rev,g,d,k) == result : T.Ctx<A> & Maybe<&2,T.Pt>}
  %Equal.sym(Array<U32> & U32,Array.get(U32,array(depth,xs),j),(array(depth,xs),h),V.get(U32,depth,0,xs,j,width,high)) :
    {T.at.hi(~A,~eq,_,l,a,b,w,rev,g,d,k) == result : T.Ctx<A> & Maybe<&2,T.Pt>}
  %Equal.sym(Array<A> & Array<A> & U32,T.slide(~A,~eq,a,b,rev,g,p,U32.sub(p,k)),(a,b,end),slide) :
    {T.at.snk(~A,_,array(depth,xs),w,rev,g,d,k,p) == result : T.Ctx<A> & Maybe<&2,T.Pt>}
  %V.set(U32,depth,0,xs,at(g,k),end,width,mid) :
    {T.at.chk(~A,on(rev,g,d,k),a,b,Array.set(U32,array(depth,xs),at(g,k),end),w,rev,g,k,end,p) == T.at.chk(~A,on(rev,g,d,k),a,b,_,w,rev,g,k,end,p) : T.Ctx<A> & Maybe<&2,T.Pt>}
  {==}

def lookup(i: Nat,j: Nat,+xs: Words(),+x: U32) ->
  {M.at(U32,0,M.write(U32,0,i,xs,x),j) == Bool.pick(U32,Nat.is_eq(i,j),x,M.at(U32,0,xs,j)) : U32}:
  match i j xs:
    case 0n 0n Nil{}: {==}
    case 0n 0n Con{_,_}: {==}
    case 0n 1n+p Nil{}: {==}
    case 0n 1n+p Con{_,_}: {==}
    case 1n+p 0n Nil{}: {==}
    case 1n+p 0n Con{_,_}: {==}
    case 1n+p 1n+q Nil{}: lookup(p,q,Nil{},x)
    case 1n+p 1n+q Con{_,t}: lookup(p,q,t,x)

def opposite(+g: T.Geo,+k: U32) -> U32: (T.geo.off(g) + T.geo.n(g) - T.geo.m(g) - k : U32)

def check(~A: Data,~a: Array<A>,~b: Array<A>,~v: Array<U32>,on: Bool,+rev: Bool,+g: T.Geo,+k: U32,+x: U32,+x0: U32,
  +depth: Nat,+ys: Words(),width: N.lt(depth,32n),room: {on == True{} : Bool} -> N.lt(U32.to_nat(opposite(g,k)),L.pow2(depth))) ->
  {T.at.chk(~A,on,a,b,v,array(depth,ys),rev,g,k,x,x0) ==
    (T.ctx.mk(~A,rev,a,b,v,array(depth,ys)),
     Bool.pick(Maybe<&2,T.Pt>,on,T.at.overlap(U32.is_le(T.geo.n(g),U32.add(x,read(ys,opposite(g,k)))),rev,g,k,x,x0),None{})) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  match on:
    case False{}: {==}
    case True{}:
      +j = opposite(g,k)
      %Equal.sym(Array<U32> & U32,Array.get(U32,array(depth,ys),j),(array(depth,ys),read(ys,j)),V.get(U32,depth,0,ys,j,width,room({==}))) :
        {T.at.hit(~A,_,a,b,v,rev,g,k,x,x0) == (T.ctx.mk(~A,rev,a,b,v,array(depth,ys)),
          T.at.overlap(U32.is_le(T.geo.n(g),U32.add(x,read(ys,j))),rev,g,k,x,x0)) : T.Ctx<A> & Maybe<&2,T.Pt>}
      {==}
