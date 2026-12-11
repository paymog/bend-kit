import Base
import ./text.bend as T
import ../lemmas/perfect.bend as P

def old_at(+rev: Bool,+g: T.Geo,+x: U32) -> U32:
  Bool.pick(U32,rev,(T.geo.os(g) + T.geo.n(g) - 1 - x : U32),(T.geo.os(g) + x : U32))

def new_at(+rev: Bool,+g: T.Geo,+y: U32) -> U32:
  Bool.pick(U32,rev,(T.geo.ns(g) + T.geo.m(g) - 1 - y : U32),(T.geo.ns(g) + y : U32))

def inside(+g: T.Geo,+x: U32,+y: U32) -> Bool:
  Bool.and(U32.is_lt(x,T.geo.n(g)),U32.is_lt(y,T.geo.m(g)))

def hit(~A: Data,~eq: A -> A -> Bool,ok: Bool,at_a: U32 -> A,at_b: U32 -> A,
  +rev: Bool,+g: T.Geo,+x: U32,+y: U32) -> Bool:
  match ok:
    case False{}: False{}
    case True{}: eq(at_a(old_at(rev,g,x)),at_b(new_at(rev,g,y)))

def Lookup(-A: Data,-a: Array<A>,-b: Array<A>,-at_a: U32 -> A,-at_b: U32 -> A,+rev: Bool,+g: T.Geo) -> Type:
  @+x: U32 -> @+y: U32 -> {inside(g,x,y) == True{} : Bool} ->
    {Array.get(A,a,old_at(rev,g,x)) == (a,at_a(old_at(rev,g,x))) : Array<A> & A} &
    {Array.get(A,b,new_at(rev,g,y)) == (b,at_b(new_at(rev,g,y))) : Array<A> & A}

def probe_exact(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,-a: Array<A>,-b: Array<A>,
  +rev: Bool,+g: T.Geo,+x: U32,+y: U32,
  reads: {Array.get(A,a,old_at(rev,g,x)) == (a,at_a(old_at(rev,g,x))) : Array<A> & A} &
    {Array.get(A,b,new_at(rev,g,y)) == (b,at_b(new_at(rev,g,y))) : Array<A> & A}) ->
  {T.probe.in(~A,~eq,True{},a,b,rev,g,x,y) == (a,b,hit(~A,~eq,True{},at_a,at_b,rev,g,x,y)) : Array<A> & Array<A> & Bool}:
  (ea,eb) = reads
  +i = old_at(rev,g,x)
  +j = new_at(rev,g,y)
  %Equal.sym(Array<A> & A,Array.get(A,a,i),(a,at_a(i)),ea) :
    {T.same.a(~A,~eq,_,b,j) == (a,b,eq(at_a(i),at_b(j))) : Array<A> & Array<A> & Bool}
  %Equal.sym(Array<A> & A,Array.get(A,b,j),(b,at_b(j)),eb) :
    {T.same.b(~A,~eq,at_a(i),a,_) == (a,b,eq(at_a(i),at_b(j))) : Array<A> & Array<A> & Bool}
  {==}

def probe_at(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,ok: Bool,-a: Array<A>,-b: Array<A>,
  +rev: Bool,+g: T.Geo,+x: U32,+y: U32,
  e: {inside(g,x,y) == ok : Bool},look: Lookup(A,a,b,at_a,at_b,rev,g)) ->
  {T.probe.in(~A,~eq,ok,a,b,rev,g,x,y) == (a,b,hit(~A,~eq,ok,at_a,at_b,rev,g,x,y)) : Array<A> & Array<A> & Bool}:
  match ok:
    case False{}: {==}
    case True{}: probe_exact(~A,~eq,~at_a,~at_b,a,b,rev,g,x,y,look(x,y,e))

def advance(n: Nat,+x: U32) -> U32:
  match n:
    case 0n: x
    case 1n+p: advance(p,U32.add(x,1))

def walk(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,fuel: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32) -> Nat:
  match fuel:
    case 0n: 0n
    case 1n+f:
      Bool.pick(Nat,hit(~A,~eq,inside(g,x,y),at_a,at_b,r,g,x,y),
        1n+walk(~A,~eq,~at_a,~at_b,f,r,g,U32.add(x,1),U32.add(y,1)),0n)

def loop(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,fuel: Nat,
  +r: Bool,+g: T.Geo,+x: U32,+y: U32) -> U32:
  advance(walk(~A,~eq,~at_a,~at_b,fuel,r,g,x,y),x)

def snake_at(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,~a: Array<A>,~b: Array<A>,
  ~r: Bool,~g: T.Geo,~look: Lookup(A,a,b,at_a,at_b,r,g),fuel: Nat,ok: Bool,+x: U32,+y: U32,
  same: {hit(~A,~eq,inside(g,x,y),at_a,at_b,r,g,x,y) == ok : Bool}) ->
  {T.snake(~A,~eq,fuel,(a,b,ok),r,g,x,y) == (a,b,loop(~A,~eq,~at_a,~at_b,fuel,r,g,x,y)) : Array<A> & Array<A> & U32}:
  match fuel ok:
    case 0n _: {==}
    case 1n+f False{}:
      %Equal.sym(Bool,hit(~A,~eq,inside(g,x,y),at_a,at_b,r,g,x,y),False{},same) :
        {(a,b,x) == (a,b,advance(Bool.pick(Nat,_,1n+walk(~A,~eq,~at_a,~at_b,f,r,g,U32.add(x,1),U32.add(y,1)),0n),x)) : Array<A> & Array<A> & U32}
      {==}
    case 1n+ +f True{}:
      +u = U32.add(x,1)
      +v = U32.add(y,1)
      +q = hit(~A,~eq,inside(g,u,v),at_a,at_b,r,g,u,v)
      +h = hit(~A,~eq,inside(g,x,y),at_a,at_b,r,g,x,y)
      %Equal.sym(Bool,h,True{},same) :
        {T.snake(~A,~eq,f,T.probe(~A,~eq,a,b,r,g,u,v),r,g,u,v) ==
          (a,b,advance(Bool.pick(Nat,_,1n+walk(~A,~eq,~at_a,~at_b,f,r,g,u,v),0n),x)) : Array<A> & Array<A> & U32}
      %Equal.sym(Array<A> & Array<A> & Bool,T.probe(~A,~eq,a,b,r,g,u,v),(a,b,q),
        probe_at(~A,~eq,~at_a,~at_b,inside(g,u,v),a,b,r,g,u,v,{==},look)) :
        {T.snake(~A,~eq,f,_,r,g,u,v) == (a,b,loop(~A,~eq,~at_a,~at_b,f,r,g,u,v)) : Array<A> & Array<A> & U32}
      snake_at(~A,~eq,~at_a,~at_b,~a,~b,~r,~g,~look,f,q,u,v,{==})

def slide(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,~a: Array<A>,~b: Array<A>,
  ~r: Bool,~g: T.Geo,~look: Lookup(A,a,b,at_a,at_b,r,g),+x: U32,+y: U32) ->
  {T.slide(~A,~eq,a,b,r,g,x,y) == (a,b,loop(~A,~eq,~at_a,~at_b,U32.to_nat(T.geo.n(g)),r,g,x,y)) : Array<A> & Array<A> & U32}:
  +f = U32.to_nat(T.geo.n(g))
  +q = hit(~A,~eq,inside(g,x,y),at_a,at_b,r,g,x,y)
  %Equal.sym(Array<A> & Array<A> & Bool,T.probe(~A,~eq,a,b,r,g,x,y),(a,b,q),
    probe_at(~A,~eq,~at_a,~at_b,inside(g,x,y),a,b,r,g,x,y,{==},look)) :
    {T.snake(~A,~eq,f,_,r,g,x,y) == (a,b,loop(~A,~eq,~at_a,~at_b,f,r,g,x,y)) : Array<A> & Array<A> & U32}
  snake_at(~A,~eq,~at_a,~at_b,~a,~b,~r,~g,~look,f,q,x,y,{==})

def Matched(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,n: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32) -> Type:
  match n:
    case 0n: Unit
    case 1n+p:
      {inside(g,x,y) == True{} : Bool} & {eq(at_a(old_at(r,g,x)),at_b(new_at(r,g,y))) == True{} : Bool} &
      Matched(~A,~eq,~at_a,~at_b,p,r,g,U32.add(x,1),U32.add(y,1))

def hit_true(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,b: Bool,
  +r: Bool,+g: T.Geo,+x: U32,+y: U32,e: {inside(g,x,y) == b : Bool},
  h: {hit(~A,~eq,b,at_a,at_b,r,g,x,y) == True{} : Bool}) ->
  {inside(g,x,y) == True{} : Bool} & {eq(at_a(old_at(r,g,x)),at_b(new_at(r,g,y))) == True{} : Bool}:
  match b:
    case True{}: (e,h)
    case False{}: Empty.absurd(({inside(g,x,y) == True{} : Bool} & {eq(at_a(old_at(r,g,x)),at_b(new_at(r,g,y))) == True{} : Bool}),P.ft(h))

def matched_cons(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,+n: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32,
  head: {inside(g,x,y) == True{} : Bool} & {eq(at_a(old_at(r,g,x)),at_b(new_at(r,g,y))) == True{} : Bool},
  tail: Matched(~A,~eq,~at_a,~at_b,n,r,g,U32.add(x,1),U32.add(y,1))) ->
  Matched(~A,~eq,~at_a,~at_b,1n+n,r,g,x,y):
  (fits,eqv) = head
  (fits,(eqv,tail))

def matched_step(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,b: Bool,
  +n: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32,
  e: {hit(~A,~eq,inside(g,x,y),at_a,at_b,r,g,x,y) == b : Bool},
  tail: Matched(~A,~eq,~at_a,~at_b,n,r,g,U32.add(x,1),U32.add(y,1))) ->
  Matched(~A,~eq,~at_a,~at_b,Bool.pick(Nat,b,1n+n,0n),r,g,x,y):
  match b:
    case False{}: Unit{}
    case True{}:
      matched_cons(~A,~eq,~at_a,~at_b,n,r,g,x,y,hit_true(~A,~eq,~at_a,~at_b,inside(g,x,y),r,g,x,y,{==},e),tail)

def walk_matches(~A: Data,~eq: A -> A -> Bool,~at_a: U32 -> A,~at_b: U32 -> A,f: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32) ->
  Matched(~A,~eq,~at_a,~at_b,walk(~A,~eq,~at_a,~at_b,f,r,g,x,y),r,g,x,y):
  match f:
    case 0n: Unit{}
    case 1n+ +p:
      +u = U32.add(x,1)
      +v = U32.add(y,1)
      matched_step(~A,~eq,~at_a,~at_b,hit(~A,~eq,inside(g,x,y),at_a,at_b,r,g,x,y),
        walk(~A,~eq,~at_a,~at_b,p,r,g,u,v),r,g,x,y,{==},walk_matches(~A,~eq,~at_a,~at_b,p,r,g,u,v))