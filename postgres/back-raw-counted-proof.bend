import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-raw-counted-proof.bend as Count
import ./back-raw-cell-proof.bend as Cell
import ./back-raw-field-proof.bend as Field
import ./back-body-image-proof.bend as Body
import ./encode-image-proof.bend as I
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def values(xs: List<&1,Cell.Cell()>) -> {C.values(xs) == Count.encoded(~Cell.Cell(),~C.value,xs) : List<&1,B.Bytes>}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}:
      Equal.cong(List<&1,B.Bytes>,List<&1,B.Bytes>,rest => Con{C.value(x),rest},C.values(t),Count.encoded(~Cell.Cell(),~C.value,t),values(t))

def fields(xs: List<&1,C.Field>) -> {C.fields.enc(xs) == Count.encoded(~C.Field,~Field.encode,xs) : List<&1,B.Bytes>}:
  match xs:
    case Nil{}: {==}
    case Con{C.Field{name,+tab,+col,+oid,+sz,+md,+fmt},rest}:
      -b = Field.encode(C.Field{name,tab,col,oid,sz,md,fmt})
      Equal.cong(List<&1,B.Bytes>,List<&1,B.Bytes>,xs0 => Con{b,xs0},C.fields.enc(rest),Count.encoded(~C.Field,~Field.encode,rest),fields(rest))

def answer(-A: Type,r: C.Cur & List<&1,A>) -> List<&1,A>:
  (_,xs) = r
  xs

def encoded_answer(-A: Type,-enc: A -> B.Bytes,+tag: U32,-make: List<&1,A> -> C.Back,-c: C.Cur,decode: C.Cur & List<&1,A>,-xs: List<&1,A>,
  step: {decode == (c,xs) : C.Cur & List<&1,A>},encodes: @ys: List<&1,A> -> {C.encode.back(make(ys)) == C.frame(tag,C.n16(Count.encoded(~A,~enc,ys))) : B.Bytes}) ->
  {C.encode.back(make(xs)) == C.frame(tag,C.n16(Count.encoded(~A,~enc,xs))) : B.Bytes}:
  %Equal.cong(C.Cur & List<&1,A>,List<&1,A>,answer(A),decode,(c,xs),step) :
    {C.encode.back(make(_)) == C.frame(tag,C.n16(Count.encoded(~A,~enc,_))) : B.Bytes}
  encodes(answer(A,decode))

def encoded(-A: Type,-enc: A -> B.Bytes,+tag: U32,make: List<&1,A> -> C.Back,xs: List<&1,A>,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+s: String,+p: String,+tail: String,+lim: Nat,
  -decode: C.Cur & List<&1,A>,eq: {s == p ++ tail : String},read: D.Read<List<&1,A>,l,t,e,True{},decode,xs,tail>,
  relation: {C.back(tag,K.cur(l,t,i,e,True{})) == C.one(List<&1,A>,make,decode) : C.Cur & C.Back},
  wire: {C.encode.back(make(xs)) == C.frame(tag,C.n16(Count.encoded(~A,~enc,xs))) : B.Bytes},image: I.Encoded<C.n16(Count.encoded(~A,~enc,xs)),p,lim>) ->
  Body.Rebuilt<tag,l,t,i,e,pos,s,lim>:
  -m = make(xs)
  Body.finish(tag,l,t,i,e,pos,s,lim,p,tail,make(xs),C.n16(Count.encoded(~A,~enc,xs)),
    (%Equal.sym(C.Cur & C.Back,C.back(tag,K.cur(l,t,i,e,True{})),C.one(List<&1,A>,make,decode),relation) : D.Read<C.Back,l,t,e,True{},_,m,tail>;
     D.bind(List<&1,A>,C.Back,l,t,e,True{},decode,xs,tail,C.one(List<&1,A>,make),m,tail,read,j => span => D.returned(C.Back,l,t,j,e,True{},m,tail,span))),eq,wire,image)

def body(-A: Type,-enc: A -> B.Bytes,+tag: U32,make: List<&1,A> -> C.Back,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+s: String,+lim: Nat,
  decode: C.Cur & List<&1,A>,relation: {C.back(tag,K.cur(l,t,i,e,True{})) == C.one(List<&1,A>,make,decode) : C.Cur & C.Back},
  encodes: @xs: List<&1,A> -> {C.encode.back(make(xs)) == C.frame(tag,C.n16(Count.encoded(~A,~enc,xs))) : B.Bytes},
  scan: Count.Counted<A,enc,l,t,e,s,lim,decode>) -> Body.Rebuilt<tag,l,t,i,e,pos,s,lim>:
  match scan:
    case Count.BadCount{fault}:
      Body.from_fault(tag,l,t,i,e,pos,s,lim,
        (%Equal.sym(C.Cur & C.Back,C.back(tag,K.cur(l,t,i,e,True{})),C.one(List<&1,A>,make,decode),relation) : Fault.Fault<C.Back,_>;
         Fault.bind(List<&1,A>,C.Back,decode,C.one(List<&1,A>,make),fault,buf => j => edge => xs => Fault.here(C.Back,buf,j,edge,make(xs)))))
    case Count.Counted{xs,+p,+tail,eq,read,image}:
      D.Read{+j,+step,span} = read
      encoded(A,enc,tag,make,xs,l,t,i,e,pos,s,p,tail,lim,decode,eq,D.Read{j,step,span},relation,encoded_answer(A,enc,tag,make,K.cur(l,t,j,e,True{}),decode,xs,step,encodes),image)

def row(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,
  room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<68,l,t,i,e,pos,s,lim>:
  body(Cell.Cell(),C.value,68,xs => C.DataRow{xs},l,t,i,e,pos,s,lim,C.list16(~Cell.Cell(),~C.col,K.cur(l,t,i,e,True{})),{==},
    xs => Equal.cong(List<&1,B.Bytes>,B.Bytes,bs => C.frame(68,C.n16(bs)),C.values(xs),Count.encoded(~Cell.Cell(),~C.value,xs),values(xs)),
    Count.list16(~Cell.Cell(),~C.col,~C.value,~(limit => fit => bound => Cell.cell(limit,fit,bound)),~Cell.bad,l,t,i,e,s,lim,store,span,room,headroom,cap))

def row_description(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,
  room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<84,l,t,i,e,pos,s,lim>:
  body(C.Field,Field.encode,84,xs => C.RowDescription{xs},l,t,i,e,pos,s,lim,C.list16(~C.Field,~C.field,K.cur(l,t,i,e,True{})),{==},
    xs => Equal.cong(List<&1,B.Bytes>,B.Bytes,bs => C.frame(84,C.n16(bs)),C.fields.enc(xs),Count.encoded(~C.Field,~Field.encode,xs),fields(xs)),
    Count.list16(~C.Field,~C.field,~Field.encode,~(limit => fit => bound => Field.field(limit,fit,bound)),~Field.bad,l,t,i,e,s,lim,store,span,room,headroom,cap))
