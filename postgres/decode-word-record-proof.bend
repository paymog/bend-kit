import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-raw-word-proof.bend as Word
import ./back-body-image-proof.bend as Body
import ./encode-image-proof.bend as I
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Shape is Data:
  End{}
  Lane{width: Word.Width,tail: Shape}

def Values(+shape: Shape) -> Data:
  match shape:
    case End{}: Unit
    case Lane{_,tail}: +Sigma<U32,_ => Values(tail)>

def bytes(+shape: Shape,vs: Values(shape)) -> List<&1,B.Bytes>:
  match shape:
    case End{}: Nil{}
    case Lane{+w,+tail}:
      (+n,rest) = vs
      Con{Word.encode(w,n),bytes(tail,rest)}

def Link(-A: Type,+w: Word.Width,-decode: C.Cur -> C.Cur & A,-step: U32 -> C.Cur -> C.Cur & A) -> Type:
  @-c: C.Cur -> @-d: C.Cur -> @-v: U32 -> {C.uint(c,Word.count(w)) == (d,v) : C.Cur & U32} -> {decode(c) == step(v,d) : C.Cur & A}

def Plan(+shape: Shape,-A: Type,-make: Values(shape) -> A,-decode: C.Cur -> C.Cur & A) -> Type:
  match shape:
    case End{}: &v: A -> (@-c: C.Cur -> {decode(c) == (c,v) : C.Cur & A}) & {v == make(Unit{}) : A}
    case Lane{+w,+tail}:
      &step: (U32 -> C.Cur -> C.Cur & A) ->
      Link(A,w,decode,step) & (@+v: U32 -> Plan(tail,A,vs => make((v,vs)),step(v)))

def fault_lane(+w: Word.Width,-A: Type,-decode: C.Cur -> C.Cur & A,
  -step: U32 -> C.Cur -> C.Cur & A,eq: Link(A,w,decode,step),
  -buf: B.Bytes,+i: U32,+e: U32,fault: Fault.Fault<U32,C.uint(Fault.stopped(buf,i,e),Word.count(w))>,
  resume: @+n: U32 -> @b: B.Bytes -> @+j: U32 -> @+k: U32 -> Fault.Fault<A,step(n,Fault.stopped(b,j,k))>) ->
  Fault.Fault<A,decode(Fault.stopped(buf,i,e))>:
  Fault.Fault{b,+j,+k,+n,word} = fault
  -c = Fault.stopped(buf,i,e)
  %Equal.sym(C.Cur & A,decode(c),step(n,Fault.stopped(b,j,k)),eq(c,Fault.stopped(b,j,k),n,word)) : Fault.Fault<A,_>
  resume(n,b,j,k)

def bad(+shape: Shape,-A: Type,-make: Values(shape) -> A,-decode: C.Cur -> C.Cur & A,plan: Plan(shape,A,make,decode),buf: B.Bytes,+i: U32,+e: U32) ->
  Fault.Fault<A,decode(Fault.stopped(buf,i,e))>:
  match shape:
    case End{}:
      (v,(eq,_)) = plan
      -c = Fault.stopped(buf,i,e)
      %Equal.sym(C.Cur & A,decode(c),(c,v),eq(c)) : Fault.Fault<A,_>
      Fault.here(A,buf,i,e,v)
    case Lane{+w,+tail}:
      (step,(eq,next)) = plan
      fault_lane(w,A,decode,step,eq,buf,i,e,Fault.uint(buf,i,e,Word.count(w)),
        n => b => j => k => bad(tail,A,vs => make((n,vs)),step(n),next(n),b,j,k))

type Receipt<-shape: Shape,-A: Type,-make: Values(shape) -> A,-l: U32,-t: T.Tree<U32>,-e: U32,-s: String,-lim: Nat,-out: C.Cur & A> is Type:
  Broken{fault: Fault.Fault<A,out>}
  Record{vals: Values(shape),prefix: String,tail: String,wire: {s == prefix ++ tail : String},
    read: D.Read<A,l,t,e,True{},out,make(vals),tail>,pieces: I.Pieces<bytes(shape,vals),prefix,lim>}

def cons(+w: Word.Width,+shape: Shape,-A: Type,-make: Values(Lane{w,shape}) -> A,+n: U32,+l: U32,+t: T.Tree<U32>,+e: U32,+s: String,+rest: String,+lim: Nat,
  -out: C.Cur & A,eq: {s == Word.text(w,n) ++ rest : String},room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),tail: Receipt<shape,A,vs => make((n,vs)),l,t,e,rest,lim,out>) ->
  Receipt<Lane{w,shape},A,make,l,t,e,s,lim,out>:
  match tail:
    case Broken{failure}: Broken{failure}
    case Record{+vs,+p,+r,wire,read,pieces}:
      +a = Word.text(w,n)
      Record{(n,vs),a ++ p,r,Body.join(s,a,rest,p,r,eq,wire),read,I.cons(Word.encode(w,n),bytes(shape,vs),a,p,lim,Word.encoded(w,n,lim,room,cap),pieces)}

def Next(+shape: Shape,+w: Word.Width,-A: Type,-make: Values(Lane{w,shape}) -> A,-step: U32 -> C.Cur -> C.Cur & A,+l: U32,+t: T.Tree<U32>,+e: U32,+lim: Nat) -> Type:
  @+n: U32 -> @+i: U32 -> @+s: String -> Plan(shape,A,vs => make((n,vs)),step(n)) -> K.Span<l,t,i,e,s> ->
  Receipt<shape,A,vs => make((n,vs)),l,t,e,s,lim,step(n,K.cur(l,t,i,e,True{}))>

def lane(+shape: Shape,+w: Word.Width,-A: Type,-make: Values(Lane{w,shape}) -> A,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,
  -decode: C.Cur -> C.Cur & A,-step: U32 -> C.Cur -> C.Cur & A,link: Link(A,w,decode,step),
  plan: @+n: U32 -> Plan(shape,A,vs => make((n,vs)),step(n)),room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),
  more: Next(shape,w,A,make,step,l,t,e,lim),scan: Word.Scan<w,l,t,i,e,True{},s>) -> Receipt<Lane{w,shape},A,make,l,t,e,s,lim,decode(K.cur(l,t,i,e,True{}))>:
  match scan:
    case Word.NoWord{failure}:
      -c = K.cur(l,t,i,e,True{})
      -d = Fault.stopped(K.bytes(l,t),i,e)
      %Equal.sym(C.Cur & A,decode(c),step(0,d),link(c,d,0,failure)) : Receipt<Lane{w,shape},A,make,l,t,e,s,lim,_>
      Broken{bad(shape,A,vs => make((0,vs)),step(0),plan(0),K.bytes(l,t),i,e)}
    case Word.GotWord{+n,+tail,eq,read}:
      D.Read{+j,opened,span} = read
      -c = K.cur(l,t,i,e,True{})
      -d = K.cur(l,t,j,e,True{})
      %Equal.sym(C.Cur & A,decode(c),step(n,d),link(c,d,n,opened)) : Receipt<Lane{w,shape},A,make,l,t,e,s,lim,_>
      cons(w,shape,A,make,n,l,t,e,s,tail,lim,step(n,K.cur(l,t,j,e,True{})),eq,room,cap,more(n,j,tail,plan(n),span))

def read(+shape: Shape,-A: Type,-make: Values(shape) -> A,-decode: C.Cur -> C.Cur & A,plan: Plan(shape,A,make,decode),+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,
  +store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,+room: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> Receipt<shape,A,make,l,t,e,s,lim,decode(K.cur(l,t,i,e,True{}))>:
  match shape:
    case End{}:
      (v,(eq,same)) = plan
      -c = K.cur(l,t,i,e,True{})
      %Equal.sym(C.Cur & A,decode(c),(c,v),eq(c)) : Receipt<shape,A,make,l,t,e,s,lim,_>
      Record{Unit{},SNil{},s,{==},D.Read{i,(%same : {(c,v) == (c,_) : C.Cur & A}; {==}),span},I.nil(lim)}
    case Lane{+w,+tail}:
      (step,(eq,next)) = plan
      lane(tail,w,A,make,l,t,i,e,s,lim,decode,step,eq,next,room,cap,n => j => r => cert => span0 => read(tail,A,vs => make((n,vs)),step(n),cert,l,t,j,e,r,lim,store,span0,room,cap),
        Word.scan(w,l,t,i,e,True{},s,lim,store,span))
