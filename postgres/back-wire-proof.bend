import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-frame-proof.bend as Frame
import ./encode-image-proof.bend as I
import ./feed-proof.bend as F
import ./frame-header-proof.bend as H
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def next(-buf: B.Bytes,-m: C.Back) -> Type:
  {C.next(C.Reader{buf,0}) == (C.Reader{buf,Frame.len_of(buf)},C.Got{m}) : C.Reader & C.Next}

def close(+tag: U32,+n: U32,+t: T.Tree<U32>,+lim: Nat,-m: C.Back,
  store: K.Store<n,t,lim>,room: N.lt(Nat.add(U32.to_nat(n),8n),lim),cap: N.le(lim,L.pow2(32n)),
  legal: {H.legal(U32.add(n,4)) == True{} : Bool},decoder: Frame.BackBody(B.b8(tag),m,F.octets(n,t),lim)) -> next(C.frame(tag,K.bytes(n,t)),m):
  Frame.frame_body(tag,n,t,lim,m,store,room,cap,
    (%Equal.sym(U32,H.size(Frame.head(tag,n)),U32.add(n,4),Frame.head_size(tag,n)) : {H.legal(_) == True{} : Bool}; legal),
    (%Equal.sym(U32,H.wire_tag(Frame.head(tag,n)),B.b8(tag),Frame.head_tag(tag,n)) : Frame.BackBody(_,m,F.octets(n,t),lim); decoder))

def body(+tag: U32,+lim: Nat,+p: String,-b: B.Bytes,-m: C.Back,
  room: N.lt(Nat.add(String.length(p),8n),lim),cap: N.le(lim,L.pow2(32n)),
  legal: {H.legal(U32.add(Frame.len_of(b),4)) == True{} : Bool},decoder: Frame.BackBody(B.b8(tag),m,p,lim),image: I.Encoded<b,p,lim>) -> next(C.frame(tag,b),m):
  I.Encoded{+n,+t,+shape,store,+view} = image
  %Equal.sym(B.Bytes,b,K.bytes(n,t),shape) : next(C.frame(tag,_),m)
  close(tag,n,t,lim,m,store,(%I.length(n,t,p,view) : N.lt(Nat.add(_,8n),lim); room),cap,
    (%shape : {H.legal(U32.add(Frame.len_of(_),4)) == True{} : Bool}; legal),
    (%Equal.sym(String,F.octets(n,t),p,view) : Frame.BackBody(B.b8(tag),m,_,lim); decoder))

def one(-A: Type,+l: U32,+t: T.Tree<U32>,+e: U32,-r: C.Cur & A,-x: A,-f: A -> C.Back,
  read: D.Read<A,l,t,e,True{},r,x,SNil{}>) -> D.Read<C.Back,l,t,e,True{},C.one(A,f,r),f(x),SNil{}>:
  D.bind(A,C.Back,l,t,e,True{},r,x,SNil{},v => C.one(A,f,v),f(x),SNil{},read,
    j => q => D.returned(C.Back,l,t,j,e,True{},f(x),SNil{},q))
