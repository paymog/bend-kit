import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-frame-proof.bend as Bk
import ./decode-front-frame-proof.bend as Front
import ./decode-values-proof.bend as R
import ./encode-frame-proof.bend as Frame
import ./encode-image-proof.bend as I
import ./encode-lanes-proof.bend as E
import ./feed-proof.bend as F
import ./feed-view-proof.bend as V
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def tag_len(+size: U32,+len: U32,+p: String,+lim: Nat,
  sized: {String.length(p) == U32.to_nat(size) : Nat},wide: {Nat.add(String.length(p),1n) == U32.to_nat(len) : Nat},
  +room: N.lt(Nat.add(U32.to_nat(size),1n),lim),cap: N.le(lim,L.pow2(32n))) -> {U32.add(size,1) == len : U32}:
  L.u32_to_nat_inj(U32.add(size,1),len,
    Equal.trans(Nat,U32.to_nat(U32.add(size,1)),Nat.add(U32.to_nat(size),1n),U32.to_nat(len),
      Bk.bounded_add(size,1,1n,1n,lim,{==},{==},room,cap),
      (%sized : {Nat.add(_,1n) == U32.to_nat(len) : Nat}; wide)))

def tagged_fit(+n: U32,+u: T.Tree<U32>,+len: U32,+t: T.Tree<U32>,+tag: U32,+lim: Nat,
  view: {F.octets(len,t) == Frame.tagged(tag,n,F.octets(n,u)) : String},
  +room: N.lt(Nat.add(U32.to_nat(n),8n),lim),+cap: N.le(lim,L.pow2(32n))) -> {U32.add(U32.add(n,4),1) == len : U32}:
  +p = F.octets(n,u)
  +size = U32.add(n,4)
  +body_size = Bk.bounded_add(n,4,4n,8n,lim,{==},{==},room,cap)
  +pkt : {String.length(Frame.packet(n,p)) == U32.to_nat(size) : Nat} = (
    %Equal.sym(Nat,U32.to_nat(size),Nat.add(U32.to_nat(n),4n),body_size) : {Nat.add(4n,String.length(p)) == _ : Nat};
    %Equal.sym(Nat,String.length(p),U32.to_nat(n),V.size(n,u)) : {Nat.add(4n,_) == Nat.add(U32.to_nat(n),4n) : Nat};
    N.add_comm(4n,U32.to_nat(n)))
  +wide = Equal.trans(Nat,Nat.add(String.length(Frame.packet(n,p)),1n),Nat.add(1n,String.length(Frame.packet(n,p))),U32.to_nat(len),
    N.add_comm(String.length(Frame.packet(n,p)),1n),I.length(len,t,Frame.tagged(tag,n,p),view))
  +small : N.lt(Nat.add(U32.to_nat(size),1n),lim) = (
    %Equal.sym(Nat,U32.to_nat(size),Nat.add(U32.to_nat(n),4n),body_size) : N.lt(Nat.add(_,1n),lim);
    %Equal.sym(Nat,Nat.add(Nat.add(U32.to_nat(n),4n),1n),Nat.add(U32.to_nat(n),5n),N.add_assoc(U32.to_nat(n),4n,1n)) : N.lt(_,lim);
    N.lt_of_le_of_lt(Nat.add(U32.to_nat(n),5n),Nat.add(U32.to_nat(n),8n),lim,N.add_le_add_left(5n,8n,U32.to_nat(n),{==}),room))
  tag_len(size,len,Frame.packet(n,p),lim,pkt,wide,small,cap)

def tagged(+phase: Front.Mode,+tag: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,-m: C.Front,
  +room: N.lt(Nat.add(U32.to_nat(n),8n),lim),cap: N.le(lim,L.pow2(32n)),
  decoder: Front.Body(Front.mode(phase),B.b8(tag),m,F.octets(n,u),lim),
  image: I.Encoded<C.frame(tag,K.bytes(n,u)),Frame.tagged(tag,n,F.octets(n,u)),lim>) ->
  {C.decode.front(Front.mode(phase),C.frame(tag,K.bytes(n,u))) == Some{m} : Maybe<&1,C.Front>}:
  I.Encoded{+len,+t,eq,+store,+view} = image
  +p = F.octets(n,u)
  %Equal.sym(B.Bytes,C.frame(tag,K.bytes(n,u)),K.bytes(len,t),eq) : {C.decode.front(Front.mode(phase),_) == Some{m} : Maybe<&1,C.Front>}
  Front.tagged_start(phase,len,t,m,Front.tag_read(Front.mode(phase),B.b8(tag),U32.add(n,4),len,t,lim,p,m,store,tagged_fit(n,u,len,t,tag,lim,view,room,cap),decoder,
    R.u8(len,t,0,len,True{},Frame.packet(n,p),lim,tag,store,Bk.full_span(len,t,Frame.tagged(tag,n,p),view))))

def body(+phase: Front.Mode,+tag: U32,+lim: Nat,-m: C.Front,-b: B.Bytes,+p: String,
  +room: N.lt(Nat.add(String.length(p),8n),lim),+cap: N.le(lim,L.pow2(32n)),
  decode: Front.Body(Front.mode(phase),B.b8(tag),m,p,lim),image: I.Encoded<b,p,lim>) ->
  {C.decode.front(Front.mode(phase),C.frame(tag,b)) == Some{m} : Maybe<&1,C.Front>}:
  I.Encoded{+len,+t,shape,+store,+view} = image
  +fit : N.lt(Nat.add(U32.to_nat(len),8n),lim) = (%I.length(len,t,p,view) : N.lt(Nat.add(_,8n),lim); room)
  %Equal.sym(B.Bytes,b,K.bytes(len,t),shape) : {C.decode.front(Front.mode(phase),C.frame(tag,_)) == Some{m} : Maybe<&1,C.Front>}
  tagged(phase,tag,len,t,lim,m,fit,cap,
    (%Equal.sym(String,F.octets(len,t),p,view) : Front.Body(Front.mode(phase),B.b8(tag),m,_,lim); decode),
    Frame.frame_image(tag,len,t,lim,store,fit,cap))

def packet_fit(+n: U32,+l: U32,+t: T.Tree<U32>,+p: String,+lim: Nat,
  width: {U32.to_nat(n) == String.length(p) : Nat},view: {F.octets(l,t) == Frame.packet(n,p) : String},
  room: N.lt(Nat.add(U32.to_nat(n),7n),lim),cap: N.le(lim,L.pow2(32n))) -> {U32.add(n,4) == l : U32}:
  L.u32_to_nat_inj(U32.add(n,4),l,
    Equal.trans(Nat,U32.to_nat(U32.add(n,4)),Nat.add(U32.to_nat(n),4n),U32.to_nat(l),
      Bk.bounded_add(n,4,4n,7n,lim,{==},{==},room,cap),
      (%Equal.sym(Nat,Nat.add(U32.to_nat(n),4n),Nat.add(4n,U32.to_nat(n)),N.add_comm(U32.to_nat(n),4n)) : {_ == U32.to_nat(l) : Nat};
       %Equal.sym(Nat,U32.to_nat(n),String.length(p),width) : {Nat.add(4n,_) == U32.to_nat(l) : Nat};
       I.length(l,t,Frame.packet(n,p),view))))

def packet_run(+code: U32,+n: U32,+l: U32,+t: T.Tree<U32>,+lim: Nat,+p: String,-m: C.Front,
  +store: K.Store<l,t,lim>,view: {F.octets(l,t) == Frame.packet(n,E.m32(code) ++ p) : String},
  fit: {U32.add(n,4) == l : U32},decode: Front.StartupBody(code,m,p,lim)) ->
  {C.decode.front(0,K.bytes(l,t)) == Some{m} : Maybe<&1,C.Front>}:
  Front.startup(code,l,t,lim,p,m,store,decode,
    (%fit : D.Read<U32,l,t,l,True{},C.uint(K.cur(l,t,0,l,True{}),4),_,E.m32(code) ++ p>;
     R.u32(l,t,0,l,True{},E.m32(code) ++ p,lim,U32.add(n,4),store,Bk.full_span(l,t,Frame.packet(n,E.m32(code) ++ p),view))))

def packet_read(+code: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,+p: String,-m: C.Front,
  +width: {U32.to_nat(n) == String.length(E.m32(code) ++ p) : Nat},+room: N.lt(Nat.add(U32.to_nat(n),7n),lim),+cap: N.le(lim,L.pow2(32n)),
  decode: Front.StartupBody(code,m,p,lim),image: I.Encoded<C.packet(K.bytes(n,u)),Frame.packet(n,F.octets(n,u)),lim>,
  text: {F.octets(n,u) == E.m32(code) ++ p : String}) ->
  {C.decode.front(0,C.packet(K.bytes(n,u))) == Some{m} : Maybe<&1,C.Front>}:
  I.Encoded{+l,+t,shape,store,+view} = image
  +s = E.m32(code) ++ p
  +exact = Equal.trans(String,F.octets(l,t),Frame.packet(n,F.octets(n,u)),Frame.packet(n,s),view,
    Equal.cong(String,String,z => Frame.packet(n,z),F.octets(n,u),s,text))
  %Equal.sym(B.Bytes,C.packet(K.bytes(n,u)),K.bytes(l,t),shape) : {C.decode.front(0,_) == Some{m} : Maybe<&1,C.Front>}
  packet_run(code,n,l,t,lim,p,m,store,exact,packet_fit(n,l,t,s,lim,width,exact,room,cap),decode)

def startup(+code: U32,+lim: Nat,+p: String,-m: C.Front,-b: B.Bytes,
  +room: N.lt(Nat.add(String.length(E.m32(code) ++ p),7n),lim),+cap: N.le(lim,L.pow2(32n)),
  decode: Front.StartupBody(code,m,p,lim),image: I.Encoded<b,E.m32(code) ++ p,lim>) ->
  {C.decode.front(0,C.packet(b)) == Some{m} : Maybe<&1,C.Front>}:
  I.Encoded{+n,+t,shape,store,+view} = image
  +width = I.length(n,t,E.m32(code) ++ p,view)
  +fit : N.lt(Nat.add(U32.to_nat(n),7n),lim) = (%width : N.lt(Nat.add(_,7n),lim); room)
  %Equal.sym(B.Bytes,b,K.bytes(n,t),shape) : {C.decode.front(0,C.packet(_)) == Some{m} : Maybe<&1,C.Front>}
  packet_read(code,n,t,lim,p,m,Equal.sym(Nat,String.length(E.m32(code) ++ p),U32.to_nat(n),width),fit,cap,decode,Frame.packet_image(n,t,lim,store,fit,cap),view)
