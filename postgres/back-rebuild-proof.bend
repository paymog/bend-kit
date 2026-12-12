import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./back-body-image-proof.bend as Body
import ./cut-proof.bend as Cut
import ./decode-frame-proof.bend as Dec
import ./decode-slice-image-proof.bend as Slice
import ./decode-octets-proof.bend as O
import ./encode-frame-proof.bend as Enc
import ./encode-image-proof.bend as I
import ./encode-lanes-proof.bend as E
import ./feed-proof.bend as F
import ./frame-next-proof.bend as Next
import ./octet-window-proof.bend as Oct
import ./frame-header-proof.bend as H
import ../bits/field-proof.bend as Bits
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def same_bytes(+l: U32,+t: T.Tree<U32>,+s: String,+lim: Nat,-out: B.Bytes,
  orig: K.Store<l,t,lim>,view: {F.octets(l,t) == s : String},image: I.Encoded<out,s,lim>) -> {out == K.bytes(l,t) : B.Bytes}:
  I.Encoded{+n,+u,shape,store,wire} = image
  Equal.trans(B.Bytes,out,K.bytes(n,u),K.bytes(l,t),shape,
    Cut.same_store(n,u,l,t,lim,store,orig,Equal.trans(String,F.octets(n,u),s,F.octets(l,t),wire,Equal.sym(String,F.octets(l,t),s,view))))

def replay_head(+tag: U32,+a: U32,+b: U32,+c: U32,+d: U32,+n: U32,
  e: {U32.add(n,4) == H.size(H.Header{B.b8(tag),B.b8(a),B.b8(b),B.b8(c),B.b8(d)}) : U32}) ->
  {H.text(Dec.head(H.wire_tag(H.Header{B.b8(tag),B.b8(a),B.b8(b),B.b8(c),B.b8(d)}),n)) == H.text(H.Header{B.b8(tag),B.b8(a),B.b8(b),B.b8(c),B.b8(d)}) : String}:
  +head : H.Header = H.Header{B.b8(tag),B.b8(a),B.b8(b),B.b8(c),B.b8(d)}
  %Equal.sym(U32,H.wire_tag(head),B.b8(tag),Bits.u32_zero_or(B.b8(tag))) : {H.text(Dec.head(_,n)) == H.text(head) : String}
  %Equal.sym(U32,B.b8(B.b8(tag)),B.b8(tag),Lane.b8_idem(tag)) : {SCon{Chr{_},E.m32(U32.add(n,4))} == H.text(head) : String}
  %Equal.sym(U32,U32.add(n,4),H.size(head),e) : {SCon{Chr{B.b8(tag)},E.m32(_)} == H.text(head) : String}
  Equal.cong(String,String,z => SCon{Chr{B.b8(tag)},z},E.m32(H.size(head)),H.length_bytes(head),O.restore4(a,b,c,d))

def image_from_body(+tag: U32,+lim: Nat,+p: String,-body: B.Bytes,
  image: I.Encoded<body,p,lim>,+room: N.lt(Nat.add(String.length(p),8n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<C.frame(tag,body),Enc.tagged(tag,Dec.len_of(body),p),lim>:
  I.Encoded{+n,+t,shape,store,+text} = image
  +fit : N.lt(Nat.add(U32.to_nat(n),8n),lim) = (%I.length(n,t,p,text) : N.lt(Nat.add(_,8n),lim); room)
  %Equal.sym(B.Bytes,body,K.bytes(n,t),shape) : I.Encoded<C.frame(tag,_),Enc.tagged(tag,Dec.len_of(_),p),lim>
  %text : I.Encoded<C.frame(tag,K.bytes(n,t)),Enc.tagged(tag,n,_),lim>
  Enc.frame_image(tag,n,t,lim,store,fit,cap)

def body_length(+n: U32,+u: T.Tree<U32>,+p: String,+lim: Nat,+size: U32,
  view: {F.octets(n,u) == p : String},width: {U32.to_nat(size) == Nat.add(4n,String.length(p)) : Nat},
  room: N.lt(Nat.add(String.length(p),8n),lim),cap: N.le(lim,L.pow2(32n))) -> {U32.add(n,4) == size : U32}:
  +x = U32.to_nat(n)
  +len = I.length(n,u,p,view)
  +fit : N.lt(Nat.add(x,8n),lim) = (%len : N.lt(Nat.add(_,8n),lim); room)
  L.u32_to_nat_inj(U32.add(n,4),size,
    Equal.trans(Nat,U32.to_nat(U32.add(n,4)),Nat.add(x,4n),U32.to_nat(size),Dec.bounded_add(n,4,4n,8n,lim,{==},{==},fit,cap),
      (%Equal.sym(Nat,U32.to_nat(size),Nat.add(4n,String.length(p)),width) : {Nat.add(x,4n) == _ : Nat};
       %Equal.sym(Nat,String.length(p),x,len) : {Nat.add(x,4n) == Nat.add(4n,_) : Nat}; N.add_comm(x,4n))))

def checked_head(+h: H.Header,+n: U32,+tail: String,
  size: {U32.add(n,4) == H.size(h) : U32},bytes: Oct.Octets(H.text(h) ++ tail)) ->
  {H.text(Dec.head(H.wire_tag(h),n)) == H.text(h) : String}:
  H.Header{+tag,+a,+b,+c,+d} = h
  (+ot,(+oa,(+ob,(+oc,(+od,_))))) = bytes
  %ot : {H.text(Dec.head(H.wire_tag(H.Header{_,a,b,c,d}),n)) == H.text(H.Header{_,a,b,c,d}) : String}
  %oa : {H.text(Dec.head(H.wire_tag(H.Header{B.b8(tag),_,b,c,d}),n)) == H.text(H.Header{B.b8(tag),_,b,c,d}) : String}
  %ob : {H.text(Dec.head(H.wire_tag(H.Header{B.b8(tag),B.b8(a),_,c,d}),n)) == H.text(H.Header{B.b8(tag),B.b8(a),_,c,d}) : String}
  %oc : {H.text(Dec.head(H.wire_tag(H.Header{B.b8(tag),B.b8(a),B.b8(b),_,d}),n)) == H.text(H.Header{B.b8(tag),B.b8(a),B.b8(b),_,d}) : String}
  %od : {H.text(Dec.head(H.wire_tag(H.Header{B.b8(tag),B.b8(a),B.b8(b),B.b8(c),_}),n)) == H.text(H.Header{B.b8(tag),B.b8(a),B.b8(b),B.b8(c),_}) : String}
  replay_head(tag,a,b,c,d,n,
    (%Equal.sym(U32,B.b8(tag),tag,ot) : {U32.add(n,4) == H.size(H.Header{_,B.b8(a),B.b8(b),B.b8(c),B.b8(d)}) : U32};
     %Equal.sym(U32,B.b8(a),a,oa) : {U32.add(n,4) == H.size(H.Header{tag,_,B.b8(b),B.b8(c),B.b8(d)}) : U32};
     %Equal.sym(U32,B.b8(b),b,ob) : {U32.add(n,4) == H.size(H.Header{tag,a,_,B.b8(c),B.b8(d)}) : U32};
     %Equal.sym(U32,B.b8(c),c,oc) : {U32.add(n,4) == H.size(H.Header{tag,a,b,_,B.b8(d)}) : U32};
     %Equal.sym(U32,B.b8(d),d,od) : {U32.add(n,4) == H.size(H.Header{tag,a,b,c,_}) : U32}; size))

def image_from_head(+h: H.Header,+n: U32,+t: T.Tree<U32>,+lim: Nat,+p: String,
  +store: K.Store<n,t,lim>,+view: {F.octets(n,t) == p : String},+room: N.lt(Nat.add(String.length(p),8n),lim),+cap: N.le(lim,L.pow2(32n)),
  width: {U32.to_nat(H.size(h)) == Nat.add(4n,String.length(p)) : Nat},oct: Oct.Octets(H.text(h) ++ p)) ->
  I.Encoded<C.frame(H.wire_tag(h),K.bytes(n,t)),H.text(h) ++ p,lim>:
  +tag = H.wire_tag(h)
  +fit : N.lt(Nat.add(U32.to_nat(n),8n),lim) = (%I.length(n,t,p,view) : N.lt(Nat.add(_,8n),lim); room)
  +head = checked_head(h,n,p,body_length(n,t,p,lim,H.size(h),view,width,room,cap),oct)
  %head : I.Encoded<C.frame(tag,K.bytes(n,t)),_ ++ p,lim>
  %view : I.Encoded<C.frame(tag,K.bytes(n,t)),H.text(Dec.head(tag,n)) ++ _,lim>
  %Equal.sym(String,Enc.tagged(tag,n,F.octets(n,t)),H.text(Dec.head(tag,n)) ++ F.octets(n,t),Dec.frame_wire(tag,n,F.octets(n,t))) :
    I.Encoded<C.frame(tag,K.bytes(n,t)),_,lim>
  Enc.frame_image(tag,n,t,lim,store,fit,cap)

def body_rebuild(+h: H.Header,+l: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+n: U32,+lim: Nat,+p: String,+q: String,-m: C.Back,-b: B.Bytes,
  +store: K.Store<l,t,lim>,window: K.Span<l,t,i,end,(H.text(h) ++ p) ++ q>,+width: {String.length(H.text(h) ++ p) == U32.to_nat(n) : Nat},
  room: N.lt(Nat.add(String.length(p),8n),lim),cap: N.le(lim,L.pow2(32n)),len: {U32.to_nat(H.size(h)) == Nat.add(4n,String.length(p)) : Nat},
  oct: Oct.Octets(H.text(h) ++ p),packed: {C.encode.back(m) == C.frame(H.wire_tag(h),b) : B.Bytes},image: I.Encoded<b,p,lim>) ->
  {C.encode.back(m) == K.bytes(Cut.count(l,i,n),Cut.tree(l,t,i,n)) : B.Bytes}:
  I.Encoded{+sz,+u,shape,dst,view} = image
  %Equal.sym(B.Bytes,C.encode.back(m),C.frame(H.wire_tag(h),b),packed) :
    {_ == K.bytes(Cut.count(l,i,n),Cut.tree(l,t,i,n)) : B.Bytes}
  %Equal.sym(B.Bytes,b,K.bytes(sz,u),shape) :
    {C.frame(H.wire_tag(h),_) == K.bytes(Cut.count(l,i,n),Cut.tree(l,t,i,n)) : B.Bytes}
  same_bytes(Cut.count(l,i,n),Cut.tree(l,t,i,n),H.text(h) ++ p,lim,C.frame(H.wire_tag(h),K.bytes(sz,u)),
    Cut.slice_store(l,t,i,n,lim,store),Slice.slice_text(l,t,i,end,n,H.text(h) ++ p,q,lim,store,width,window),
    image_from_head(h,sz,u,lim,p,dst,view,room,cap,len,oct))

type Complete<-l: U32,-t: T.Tree<U32>,-i: U32,-end: U32,-n: U32> is Type:
  Rejected{next: {C.next(Next.reader(l,t,i)) == (Next.reader(l,t,i),C.Bad{}) : C.Reader & C.Next}}
  Exact{m: C.Back,next: {C.next(Next.reader(l,t,i)) == (Next.reader(l,t,end),C.Got{m}) : C.Reader & C.Next},
    wire: {C.encode.back(m) == K.bytes(Cut.count(l,i,n),Cut.tree(l,t,i,n)) : B.Bytes}}

def complete(+h: H.Header,+l: U32,+t: T.Tree<U32>,+i: U32,+n: U32,+lim: Nat,+p: String,+q: String,
  store: K.Store<l,t,lim>,window: K.Span<l,t,i,l,(H.text(h) ++ p) ++ q>,width: {String.length(H.text(h) ++ p) == U32.to_nat(n) : Nat},
  room: N.lt(Nat.add(String.length(p),8n),lim),cap: N.le(lim,L.pow2(32n)),len: {U32.to_nat(H.size(h)) == Nat.add(4n,String.length(p)) : Nat},
  oct: Oct.Octets(H.text(h) ++ p),
  dispatch: {C.next(Next.reader(l,t,i)) == Next.body(H.wire_tag(h),l,t,i,H.size(h)) : C.Reader & C.Next},
  decoded: Body.Rebuilt<H.wire_tag(h),l,t,U32.add(i,5),Next.edge(i,H.size(h)),i,p,lim>) -> Complete<l,t,i,Next.edge(i,H.size(h)),n>:
  match decoded:
    case Body.BadBody{bad}:
      Rejected{Equal.trans(C.Reader & C.Next,C.next(Next.reader(l,t,i)),Next.body(H.wire_tag(h),l,t,i,H.size(h)),(Next.reader(l,t,i),C.Bad{}),dispatch,bad)}
    case Body.GoodBody{m,+sz,+u,got,frame,dst,view}:
      Exact{m,Equal.trans(C.Reader & C.Next,C.next(Next.reader(l,t,i)),Next.body(H.wire_tag(h),l,t,i,H.size(h)),(Next.reader(l,t,Next.edge(i,H.size(h))),C.Got{m}),dispatch,got),
        body_rebuild(h,l,t,i,l,n,lim,p,q,m,K.bytes(sz,u),store,window,width,room,cap,len,oct,frame,I.Encoded{sz,u,{==},dst,view})}
