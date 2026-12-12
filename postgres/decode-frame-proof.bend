import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./frame-header-proof.bend as H
import ./frame-next-proof.bend as Next
import ./frame-span-proof.bend as Span
import ./encode-value-proof.bend as W
import ./encode-lanes-proof.bend as E
import ./encode-frame-proof.bend as Frame
import ./encode-image-proof.bend as I
import ./feed-proof.bend as F
import ./feed-span-proof.bend as Ready
import ./feed-view-proof.bend as View
import ./decode-fields-proof.bend as D
import ./decode-finish-proof.bend as Finish
import ./decode-values-proof.bend as V
import ../bits/field-proof.bend as Bits
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def head(+tag: U32,+n: U32) -> H.Header:
  +w = U32.add(n,4)
  H.Header{B.b8(tag),B.b8(E.byte_at(3n,w)),B.b8(E.byte_at(2n,w)),B.b8(E.byte_at(1n,w)),B.b8(w)}

def head_size(+tag: U32,+n: U32) -> {H.size(head(tag,n)) == U32.add(n,4) : U32}: W.value32(U32.add(n,4))
def head_tag(+tag: U32,+n: U32) -> {H.wire_tag(head(tag,n)) == B.b8(tag) : U32}: Bits.u32_zero_or(B.b8(tag))

def full_span(+len: U32,+t: T.Tree<U32>,+s: String,e: {F.octets(len,t) == s : String}) -> K.Span<len,t,0,len,s>:
  %Equal.sym(String,String.drop(F.octets(len,t),0n),F.octets(len,t),View.drop_zero(F.octets(len,t))) : K.Span<len,t,0,len,s>
  Ready.reset(len,t,s,(%Equal.sym(String,String.drop(F.octets(len,t),0n),F.octets(len,t),View.drop_zero(F.octets(len,t))) : {_ == s : String}; e))

def bounded_add(+n: U32,+k: U32,+width: Nat,+margin: Nat,+lim: Nat,
  +k_eq: {U32.to_nat(k) == width : Nat},le: N.le(width,margin),room: N.lt(Nat.add(U32.to_nat(n),margin),lim),cap: N.le(lim,L.pow2(32n))) ->
  {U32.to_nat(U32.add(n,k)) == Nat.add(U32.to_nat(n),width) : Nat}:
  +x = U32.to_nat(n)
  +fit : N.lt(Nat.add(x,width),L.pow2(32n)) = N.lt_of_lt_of_le(Nat.add(x,width),lim,L.pow2(32n),N.lt_of_le_of_lt(Nat.add(x,width),Nat.add(x,margin),lim,N.add_le_add_left(width,margin,x,le),room),cap)
  %k_eq : {U32.to_nat(U32.add(n,k)) == Nat.add(x,_) : Nat}
  L.u32_add_nat(n,k,(%Equal.sym(Nat,U32.to_nat(k),width,k_eq) : N.lt(Nat.add(x,_),L.pow2(32n)); fit))

def length_value(+tag: U32,+n: U32,+s: String,+lim: Nat,size: {U32.to_nat(n) == String.length(s) : Nat},
  room: N.lt(Nat.add(U32.to_nat(n),8n),lim),cap: N.le(lim,L.pow2(32n))) ->
  {U32.to_nat(H.size(head(tag,n))) == Nat.add(4n,String.length(s)) : Nat}:
  +x = U32.to_nat(n)
  +add = bounded_add(n,4,4n,8n,lim,{==},{==},room,cap)
  %Equal.sym(U32,H.size(head(tag,n)),U32.add(n,4),head_size(tag,n)) : {U32.to_nat(_) == Nat.add(4n,String.length(s)) : Nat}
  %size : {U32.to_nat(U32.add(n,4)) == Nat.add(4n,_) : Nat}
  Equal.trans(Nat,U32.to_nat(U32.add(n,4)),Nat.add(x,4n),Nat.add(4n,x),add,N.add_comm(x,4n))

def BackBody(-tag: U32,-m: C.Back,-s: String,-lim: Nat) -> Type:
  @+len: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+end: U32 -> K.Store<len,t,lim> -> K.Span<len,t,i,end,s> ->
    D.Read<C.Back,len,t,end,True{},C.back(tag,K.cur(len,t,i,end,True{})),m,SNil{}>

def back_parts(+h: H.Header,+len: U32,+t: T.Tree<U32>,+body: String,+lim: Nat,-m: C.Back,
  +store: K.Store<len,t,lim>,legal: {H.legal(H.size(h)) == True{} : Bool},eq: {C.next(Next.reader(len,t,0)) == C.next.size(H.legal(H.size(h)),H.wire_tag(h),0,len,H.size(h),K.bytes(len,t)) : C.Reader & C.Next},
  parts: Span.Parts<len,t,0,H.size(h),body,SNil{}>,decode: BackBody(H.wire_tag(h),m,body,lim)) ->
  {C.next(Next.reader(len,t,0)) == (Next.reader(len,t,len),C.Got{m}) : C.Reader & C.Next}:
  Span.Parts{fits,payload,unread} = parts
  +e = Next.edge(0,H.size(h))
  -out = Next.body(H.wire_tag(h),len,t,0,H.size(h))
  %Equal.sym(C.Reader & C.Next,C.next(Next.reader(len,t,0)),out,Next.whole(h,len,t,0,C.next(Next.reader(len,t,0)),eq,legal,fits)) :
    {_ == (Next.reader(len,t,len),C.Got{m}) : C.Reader & C.Next}
  %V.end_pos(len,t,e,len,unread) : {out == (Next.reader(len,t,_),C.Got{m}) : C.Reader & C.Next}
  Finish.back(len,t,0,e,C.back(H.wire_tag(h),K.cur(len,t,5,e,True{})),m,decode(len,t,5,e,store,payload))

def back_frame(+h: H.Header,+len: U32,+t: T.Tree<U32>,+p: String,+lim: Nat,-m: C.Back,
  +store: K.Store<len,t,lim>,legal: {H.legal(H.size(h)) == True{} : Bool},width: {U32.to_nat(H.size(h)) == Nat.add(4n,String.length(p)) : Nat},
  +span: K.Span<len,t,0,len,H.text(h) ++ p>,decode: BackBody(H.wire_tag(h),m,p,lim)) ->
  {C.next(Next.reader(len,t,0)) == (Next.reader(len,t,len),C.Got{m}) : C.Reader & C.Next}:
  back_parts(h,len,t,p,lim,m,store,legal,H.dispatch(h,len,t,0,p,lim,store,span),
    Span.parts(h,len,t,0,p,SNil{},D.transport(len,t,0,len,H.text(h) ++ p,H.text(h) ++ (p ++ SNil{}),
      Equal.cong(String,String,x => H.text(h) ++ x,p,p ++ SNil{},Equal.sym(String,p ++ SNil{},p,P.append_nil(p))),span),width),decode)

def len_of(b: B.Bytes) -> U32:
  B.Bytes{+n,_} = b
  n

def encoded_back(+tag: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,+p: String,-m: C.Back,
  +size: {U32.to_nat(n) == String.length(p) : Nat},+room: N.lt(Nat.add(U32.to_nat(n),8n),lim),+cap: N.le(lim,L.pow2(32n)),
  legal: {H.legal(H.size(head(tag,n))) == True{} : Bool},decode: BackBody(H.wire_tag(head(tag,n)),m,p,lim),
  encoded: I.Encoded<C.frame(tag,K.bytes(n,u)),H.text(head(tag,n)) ++ p,lim>) ->
  {C.next(C.Reader{C.frame(tag,K.bytes(n,u)),0}) ==
    (C.Reader{C.frame(tag,K.bytes(n,u)),len_of(C.frame(tag,K.bytes(n,u)))},C.Got{m}) : C.Reader & C.Next}:
  I.Encoded{+len,+t,shape,store,text} = encoded
  %Equal.sym(B.Bytes,C.frame(tag,K.bytes(n,u)),K.bytes(len,t),shape) :
    {C.next(C.Reader{_,0}) == (C.Reader{_,len_of(_)},C.Got{m}) : C.Reader & C.Next}
  back_frame(head(tag,n),len,t,p,lim,m,store,legal,length_value(tag,n,p,lim,size,room,cap),full_span(len,t,H.text(head(tag,n)) ++ p,text),decode)

def frame_wire(+tag: U32,+n: U32,+s: String) ->
  {Frame.tagged(tag,n,s) == H.text(head(tag,n)) ++ s : String}:
  {==}

def frame_body(+tag: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,-m: C.Back,+store: K.Store<n,u,lim>,
  +room: N.lt(Nat.add(U32.to_nat(n),8n),lim),+cap: N.le(lim,L.pow2(32n)),
  legal: {H.legal(H.size(head(tag,n))) == True{} : Bool},decoder: BackBody(H.wire_tag(head(tag,n)),m,F.octets(n,u),lim)) ->
  {C.next(C.Reader{C.frame(tag,K.bytes(n,u)),0}) ==
    (C.Reader{C.frame(tag,K.bytes(n,u)),len_of(C.frame(tag,K.bytes(n,u)))},C.Got{m}) : C.Reader & C.Next}:
  +p = F.octets(n,u)
  encoded_back(tag,n,u,lim,p,m,Equal.sym(Nat,String.length(p),U32.to_nat(n),View.size(n,u)),room,cap,legal,decoder,
    (%frame_wire(tag,n,p) : I.Encoded<C.frame(tag,K.bytes(n,u)),_,lim>; Frame.frame_image(tag,n,u,lim,store,room,cap)))