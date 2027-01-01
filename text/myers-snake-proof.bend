import Base
import ./text.bend as T
import ./myers-lookup-table-proof.bend as Grid
import ../lemmas/perfect.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def old_at(+rev: Bool,+g: T.Geo,+x: U32) -> U32:
  Bool.pick(U32,rev,(T.geo.os(g) + T.geo.n(g) - 1 - x : U32),(T.geo.os(g) + x : U32))

def new_at(+rev: Bool,+g: T.Geo,+y: U32) -> U32:
  Bool.pick(U32,rev,(T.geo.ns(g) + T.geo.m(g) - 1 - y : U32),(T.geo.ns(g) + y : U32))

def inside(+g: T.Geo,+x: U32,+y: U32) -> Bool:
  Bool.and(U32.is_lt(x,T.geo.n(g)),U32.is_lt(y,T.geo.m(g)))

def hit(~E: Data,~A: Data,~eq: A -> A -> Bool,ok: Bool,at_a: E -> U32 -> A,at_b: E -> U32 -> A,+lookup_state: E,
  +rev: Bool,+g: T.Geo,+x: U32,+y: U32) -> Bool:
  match ok:
    case False{}: False{}
    case True{}: eq(at_a(lookup_state,old_at(rev,g,x)),at_b(lookup_state,new_at(rev,g,y)))

def Read(-E: Data,-A: Data,-arr: Array<A>,-at: E -> U32 -> A,+state: E,+p: U32) -> Data:
  {Array.get(A,arr,p) == (arr,at(state,p)) : Array<A> & A}

def Lookup(-E: Data,-A: Data,-a: Array<A>,-b: Array<A>,-at_a: E -> U32 -> A,-at_b: E -> U32 -> A,+state: E,+rev: Bool,+g: T.Geo) -> Data:
  +Sigma<Grid.Entries((p => Read(E,A,a,at_a,state,old_at(rev,g,U32.from_nat(p)))),U32.to_nat(T.geo.n(g))),
    _ => Grid.Entries((p => Read(E,A,b,at_b,state,new_at(rev,g,U32.from_nat(p)))),U32.to_nat(T.geo.m(g)))>

def show_inside(a: Bool,b: Bool,on: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool} & {b == True{} : Bool}:
  match a:
    case True{}: ({==},on)
    case False{}: Empty.absurd({False{} == True{} : Bool} & {b == True{} : Bool},P.ft(on))

def index_bound(+p: U32,+len: U32,on: {U32.is_lt(p,len) == True{} : Bool}) -> N.lt(U32.to_nat(p),U32.to_nat(len)):
  %L.u32_is_lt_nat(p,len) : {_ == True{} : Bool}
  on

def at_index(-entry: U32 -> Data,+p: U32,+len: U32,lt: {U32.is_lt(p,len) == True{} : Bool},
  table: Grid.Entries((k => entry(U32.from_nat(k))),U32.to_nat(len))) -> entry(p):
  %L.u32_from_to_nat(p) : entry(_)
  Grid.lookup((k => entry(U32.from_nat(k))),U32.to_nat(len),U32.to_nat(p),index_bound(p,len,lt),table)

def fields(-E: Data,-A: Data,-a: Array<A>,-b: Array<A>,-at_a: E -> U32 -> A,-at_b: E -> U32 -> A,+state: E,+rev: Bool,+g: T.Geo,+x: U32,+y: U32,
  look: Lookup(E,A,a,b,at_a,at_b,state,rev,g),bounds: {U32.is_lt(x,T.geo.n(g)) == True{} : Bool} & {U32.is_lt(y,T.geo.m(g)) == True{} : Bool}) ->
  Read(E,A,a,at_a,state,old_at(rev,g,x)) & Read(E,A,b,at_b,state,new_at(rev,g,y)):
  (left,right) = look
  (hx,hy) = bounds
  (at_index((p => Read(E,A,a,at_a,state,old_at(rev,g,p))),x,T.geo.n(g),hx,left),
    at_index((p => Read(E,A,b,at_b,state,new_at(rev,g,p))),y,T.geo.m(g),hy,right))

def probe_exact(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,
  +rev: Bool,+g: T.Geo,+x: U32,+y: U32,
  reads: {Array.get(A,a,old_at(rev,g,x)) == (a,at_a(lookup_state,old_at(rev,g,x))) : Array<A> & A} &
    {Array.get(A,b,new_at(rev,g,y)) == (b,at_b(lookup_state,new_at(rev,g,y))) : Array<A> & A}) ->
  {T.probe.in(~A,~eq,True{},a,b,rev,g,x,y) == (a,b,hit(~E,~A,~eq,True{},at_a,at_b,lookup_state,rev,g,x,y)) : Array<A> & Array<A> & Bool}:
  (ea,eb) = reads
  +i = old_at(rev,g,x)
  +j = new_at(rev,g,y)
  %Equal.sym(Array<A> & A,Array.get(A,a,i),(a,at_a(lookup_state,i)),ea) :
    {T.same.a(~A,~eq,_,b,j) == (a,b,eq(at_a(lookup_state,i),at_b(lookup_state,j))) : Array<A> & Array<A> & Bool}
  %Equal.sym(Array<A> & A,Array.get(A,b,j),(b,at_b(lookup_state,j)),eb) :
    {T.same.b(~A,~eq,at_a(lookup_state,i),a,_) == (a,b,eq(at_a(lookup_state,i),at_b(lookup_state,j))) : Array<A> & Array<A> & Bool}
  {==}

def probe_at(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,ok: Bool,-a: Array<A>,-b: Array<A>,
  +rev: Bool,+g: T.Geo,+x: U32,+y: U32,
  e: {inside(g,x,y) == ok : Bool},look: Lookup(E,A,a,b,at_a,at_b,lookup_state,rev,g)) ->
  {T.probe.in(~A,~eq,ok,a,b,rev,g,x,y) == (a,b,hit(~E,~A,~eq,ok,at_a,at_b,lookup_state,rev,g,x,y)) : Array<A> & Array<A> & Bool}:
  match ok:
    case False{}: {==}
    case True{}: probe_exact(~E,~A,~eq,~at_a,~at_b,lookup_state,a,b,rev,g,x,y,
      fields(E,A,a,b,at_a,at_b,lookup_state,rev,g,x,y,look,show_inside(U32.is_lt(x,T.geo.n(g)),U32.is_lt(y,T.geo.m(g)),e)))

def advance(n: Nat,+x: U32) -> U32:
  match n:
    case 0n: x
    case 1n+p: advance(p,U32.add(x,1))

def walk(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,fuel: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32) -> Nat:
  match fuel:
    case 0n: 0n
    case 1n+f:
      Bool.pick(Nat,hit(~E,~A,~eq,inside(g,x,y),at_a,at_b,lookup_state,r,g,x,y),
        1n+walk(~E,~A,~eq,~at_a,~at_b,lookup_state,f,r,g,U32.add(x,1),U32.add(y,1)),0n)

def loop(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,fuel: Nat,
  +r: Bool,+g: T.Geo,+x: U32,+y: U32) -> U32:
  advance(walk(~E,~A,~eq,~at_a,~at_b,lookup_state,fuel,r,g,x,y),x)

def snake_at(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,
  +r: Bool,+g: T.Geo,+look: Lookup(E,A,a,b,at_a,at_b,lookup_state,r,g),fuel: Nat,ok: Bool,+x: U32,+y: U32,
  same: {hit(~E,~A,~eq,inside(g,x,y),at_a,at_b,lookup_state,r,g,x,y) == ok : Bool}) ->
  {T.snake(~A,~eq,fuel,(a,b,ok),r,g,x,y) == (a,b,loop(~E,~A,~eq,~at_a,~at_b,lookup_state,fuel,r,g,x,y)) : Array<A> & Array<A> & U32}:
  match fuel ok:
    case 0n _: {==}
    case 1n+f False{}:
      %Equal.sym(Bool,hit(~E,~A,~eq,inside(g,x,y),at_a,at_b,lookup_state,r,g,x,y),False{},same) :
        {(a,b,x) == (a,b,advance(Bool.pick(Nat,_,1n+walk(~E,~A,~eq,~at_a,~at_b,lookup_state,f,r,g,U32.add(x,1),U32.add(y,1)),0n),x)) : Array<A> & Array<A> & U32}
      {==}
    case 1n+ +f True{}:
      +u = U32.add(x,1)
      +v = U32.add(y,1)
      +q = hit(~E,~A,~eq,inside(g,u,v),at_a,at_b,lookup_state,r,g,u,v)
      +h = hit(~E,~A,~eq,inside(g,x,y),at_a,at_b,lookup_state,r,g,x,y)
      %Equal.sym(Bool,h,True{},same) :
        {T.snake(~A,~eq,f,T.probe(~A,~eq,a,b,r,g,u,v),r,g,u,v) ==
          (a,b,advance(Bool.pick(Nat,_,1n+walk(~E,~A,~eq,~at_a,~at_b,lookup_state,f,r,g,u,v),0n),x)) : Array<A> & Array<A> & U32}
      %Equal.sym(Array<A> & Array<A> & Bool,T.probe(~A,~eq,a,b,r,g,u,v),(a,b,q),
        probe_at(~E,~A,~eq,~at_a,~at_b,lookup_state,inside(g,u,v),a,b,r,g,u,v,{==},look)) :
        {T.snake(~A,~eq,f,_,r,g,u,v) == (a,b,loop(~E,~A,~eq,~at_a,~at_b,lookup_state,f,r,g,u,v)) : Array<A> & Array<A> & U32}
      snake_at(~E,~A,~eq,~at_a,~at_b,lookup_state,a,b,r,g,look,f,q,u,v,{==})

def slide(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,
  +r: Bool,+g: T.Geo,+look: Lookup(E,A,a,b,at_a,at_b,lookup_state,r,g),+x: U32,+y: U32) ->
  {T.slide(~A,~eq,a,b,r,g,x,y) == (a,b,loop(~E,~A,~eq,~at_a,~at_b,lookup_state,U32.to_nat(T.geo.n(g)),r,g,x,y)) : Array<A> & Array<A> & U32}:
  +f = U32.to_nat(T.geo.n(g))
  +q = hit(~E,~A,~eq,inside(g,x,y),at_a,at_b,lookup_state,r,g,x,y)
  %Equal.sym(Array<A> & Array<A> & Bool,T.probe(~A,~eq,a,b,r,g,x,y),(a,b,q),
    probe_at(~E,~A,~eq,~at_a,~at_b,lookup_state,inside(g,x,y),a,b,r,g,x,y,{==},look)) :
    {T.snake(~A,~eq,f,_,r,g,x,y) == (a,b,loop(~E,~A,~eq,~at_a,~at_b,lookup_state,f,r,g,x,y)) : Array<A> & Array<A> & U32}
  snake_at(~E,~A,~eq,~at_a,~at_b,lookup_state,a,b,r,g,look,f,q,x,y,{==})

def Matched(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,n: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32) -> Type:
  match n:
    case 0n: Unit
    case 1n+p:
      {inside(g,x,y) == True{} : Bool} & {eq(at_a(lookup_state,old_at(r,g,x)),at_b(lookup_state,new_at(r,g,y))) == True{} : Bool} &
      Matched(~E,~A,~eq,~at_a,~at_b,lookup_state,p,r,g,U32.add(x,1),U32.add(y,1))

def hit_true(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,b: Bool,
  +r: Bool,+g: T.Geo,+x: U32,+y: U32,e: {inside(g,x,y) == b : Bool},
  h: {hit(~E,~A,~eq,b,at_a,at_b,lookup_state,r,g,x,y) == True{} : Bool}) ->
  {inside(g,x,y) == True{} : Bool} & {eq(at_a(lookup_state,old_at(r,g,x)),at_b(lookup_state,new_at(r,g,y))) == True{} : Bool}:
  match b:
    case True{}: (e,h)
    case False{}: Empty.absurd(({inside(g,x,y) == True{} : Bool} & {eq(at_a(lookup_state,old_at(r,g,x)),at_b(lookup_state,new_at(r,g,y))) == True{} : Bool}),P.ft(h))

def matched_cons(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,+n: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32,
  head: {inside(g,x,y) == True{} : Bool} & {eq(at_a(lookup_state,old_at(r,g,x)),at_b(lookup_state,new_at(r,g,y))) == True{} : Bool},
  tail: Matched(~E,~A,~eq,~at_a,~at_b,lookup_state,n,r,g,U32.add(x,1),U32.add(y,1))) ->
  Matched(~E,~A,~eq,~at_a,~at_b,lookup_state,1n+n,r,g,x,y):
  (fits,eqv) = head
  (fits,(eqv,tail))

def matched_step(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,b: Bool,
  +n: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32,
  e: {hit(~E,~A,~eq,inside(g,x,y),at_a,at_b,lookup_state,r,g,x,y) == b : Bool},
  tail: Matched(~E,~A,~eq,~at_a,~at_b,lookup_state,n,r,g,U32.add(x,1),U32.add(y,1))) ->
  Matched(~E,~A,~eq,~at_a,~at_b,lookup_state,Bool.pick(Nat,b,1n+n,0n),r,g,x,y):
  match b:
    case False{}: Unit{}
    case True{}:
      matched_cons(~E,~A,~eq,~at_a,~at_b,lookup_state,n,r,g,x,y,hit_true(~E,~A,~eq,~at_a,~at_b,lookup_state,inside(g,x,y),r,g,x,y,{==},e),tail)

def walk_matches(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,f: Nat,+r: Bool,+g: T.Geo,+x: U32,+y: U32) ->
  Matched(~E,~A,~eq,~at_a,~at_b,lookup_state,walk(~E,~A,~eq,~at_a,~at_b,lookup_state,f,r,g,x,y),r,g,x,y):
  match f:
    case 0n: Unit{}
    case 1n+ +p:
      +u = U32.add(x,1)
      +v = U32.add(y,1)
      matched_step(~E,~A,~eq,~at_a,~at_b,lookup_state,hit(~E,~A,~eq,inside(g,x,y),at_a,at_b,lookup_state,r,g,x,y),
        walk(~E,~A,~eq,~at_a,~at_b,lookup_state,p,r,g,u,v),r,g,x,y,{==},walk_matches(~E,~A,~eq,~at_a,~at_b,lookup_state,p,r,g,u,v))