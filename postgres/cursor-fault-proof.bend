import Base
import ./codec.bend as C
import bend-kit-bytes@0.3.3.3/bytes.bend as B

def stopped(buf: B.Bytes,+i: U32,+e: U32) -> C.Cur: C.Cur{buf,i,e,False{}}

type Fault<-A: Type,-r: C.Cur & A> is Type:
  Fault{buf: B.Bytes,pos: U32,end: U32,item: A,step: {r == (stopped(buf,pos,end),item) : C.Cur & A}}

def here(-A: Type,buf: B.Bytes,+i: U32,+e: U32,x: A) -> Fault<A,(stopped(buf,i,e),x)>:
  Fault{buf,i,e,x,{==}}

def bind(-A: Type,-Z: Type,-r: C.Cur & A,-f: (C.Cur & A) -> (C.Cur & Z),h: Fault<A,r>,
  next: @buf: B.Bytes -> @+i: U32 -> @+e: U32 -> @x: A -> Fault<Z,f((stopped(buf,i,e),x))>) -> Fault<Z,f(r)>:
  Fault{buf,+i,+e,x,step} = h
  %Equal.sym(C.Cur & A,r,(stopped(buf,i,e),x),step) : Fault<Z,f(_)>
  next(buf,i,e,x)

def uint_got(+i: U32,+n: U32,+e: U32,r: B.Bytes & Maybe<&2,U32>) -> Fault<U32,C.uint.got(i,n,e,False{},r)>:
  (buf,m) = r
  match m:
    case None{}: here(U32,buf,i,e,0)
    case Some{+v}: here(U32,buf,U32.add(i,n),e,v)

def uint_at(fits: Bool,buf: B.Bytes,+i: U32,+e: U32,+n: U32) -> Fault<U32,C.uint.at(fits,buf,i,n,e,False{})>:
  match fits:
    case False{}: here(U32,buf,i,e,0)
    case True{}: uint_got(i,n,e,B.uint(buf,i,n,True{}))

def uint(buf: B.Bytes,+i: U32,+e: U32,+n: U32) -> Fault<U32,C.uint(stopped(buf,i,e),n)>:
  uint_at(B.fits(e,i,n),buf,i,e,n)

def take_got(+i: U32,+e: U32,r: B.Bytes & B.Bytes) -> Fault<B.Bytes,C.take.got(i,e,False{},r)>:
  (buf,s) = r
  here(B.Bytes,buf,i,e,s)

def take_at(fits: Bool,buf: B.Bytes,+i: U32,+e: U32,+n: U32) -> Fault<B.Bytes,C.take.at(fits,buf,i,n,e,False{})>:
  match fits:
    case False{}: here(B.Bytes,buf,i,e,B.new(0))
    case True{}: take_got(U32.add(i,n),e,B.slice(buf,i,n))

def take(buf: B.Bytes,+i: U32,+e: U32,+n: U32) -> Fault<B.Bytes,C.take(stopped(buf,i,e),n)>:
  take_at(B.fits(e,i,n),buf,i,e,n)

def cstr_in(fits: Bool,buf: B.Bytes,+i: U32,+j: U32,+e: U32) -> Fault<B.Bytes,C.cstr.in(fits,buf,i,j,e,False{})>:
  match fits:
    case False{}: here(B.Bytes,buf,i,e,B.new(0))
    case True{}: take_got(U32.add(j,1),e,B.slice(buf,i,U32.sub(j,i)))

def cstr_at(+i: U32,+e: U32,r: B.Bytes & Maybe<&2,U32>) -> Fault<B.Bytes,C.cstr.at(i,e,False{},r)>:
  (buf,m) = r
  match m:
    case None{}: here(B.Bytes,buf,i,e,B.new(0))
    case Some{+j}: cstr_in(U32.is_lt(j,e),buf,i,j,e)

def cstr(buf: B.Bytes,+i: U32,+e: U32) -> Fault<B.Bytes,C.cstr(stopped(buf,i,e))>:
  cstr_at(i,e,B.find.from(buf,C.nul(),i))

def next(+pos: U32,-r: C.Cur & C.Back,h: Fault<C.Back,r>) ->
  &buf: B.Bytes -> {C.next.body(pos,r) == (C.Reader{buf,pos},C.Bad{}) : C.Reader & C.Next}:
  Fault{buf,+i,+e,m,step} = h
  (buf,(%Equal.sym(C.Cur & C.Back,r,(stopped(buf,i,e),m),step) : {C.next.body(pos,_) == (C.Reader{buf,pos},C.Bad{}) : C.Reader & C.Next}; {==}))
