import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as V
import ./decode-frame-proof.bend as Frame
import ./back-wire-proof.bend as Back
import ./back-names-proof.bend as Names
import ./encode-image-proof.bend as I
import ./encode-lanes-proof.bend as E
import ./frame-header-proof.bend as H
import ./feed-proof.bend as F
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def AuthBody(+code: U32,+p: String,-m: C.Back,+lim: Nat) -> Type:
  @+l: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+e: U32 -> K.Store<l,t,lim> -> K.Span<l,t,i,e,p> ->
    D.Read<C.Back,l,t,e,True{},C.auth.of(C.auth.form(code),code,K.cur(l,t,i,e,True{})),m,SNil{}>

def after_code(+code: U32,+p: String,-m: C.Back,+lim: Nat,decode: AuthBody(code,p,m,lim)) -> Frame.BackBody(82,m,E.m32(code) ++ p,lim):
  l => t => i => e => +store => span =>
    D.bind(U32,C.Back,l,t,e,True{},C.uint(K.cur(l,t,i,e,True{}),4),code,p,C.auth,m,SNil{},
      V.u32(l,t,i,e,True{},p,lim,code,store,span),j => s => decode(l,t,j,e,store,s))

def packet(+code: U32,+lim: Nat,+p: String,-b: B.Bytes,-m: C.Back,
  room: N.lt(Nat.add(String.length(E.m32(code) ++ p),8n),lim),space: N.lt(Nat.add(String.length(E.m32(code) ++ p),3n),lim),
  headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),legal: {H.legal(U32.add(Frame.len_of(B.append(C.be32(code),b)),4)) == True{} : Bool},
  decode: AuthBody(code,p,m,lim),image: I.Encoded<b,p,lim>) -> Back.next(C.auth.enc(code,b),m):
  Back.body(82,lim,E.m32(code) ++ p,B.append(C.be32(code),b),m,room,cap,legal,after_code(code,p,m,lim,decode),
    I.append(C.be32(code),b,E.m32(code),p,lim,I.be32(code,lim,headroom,cap),image,space))

def ok(+lim: Nat,+room: N.lt(12n,lim),+cap: N.le(lim,L.pow2(32n))) -> Back.next(C.encode.back(C.AuthOk{}),C.AuthOk{}):
  +small = N.lt_of_le_of_lt(7n,12n,lim,{==},room)
  packet(0,lim,SNil{},B.new(0),C.AuthOk{},room,small,small,cap,{==},
    l => t => i => e => _ => span => D.returned(C.Back,l,t,i,e,True{},C.AuthOk{},SNil{},span),I.empty(lim,N.lt_of_le_of_lt(3n,12n,lim,{==},room),cap))

def clear(+lim: Nat,+room: N.lt(12n,lim),+cap: N.le(lim,L.pow2(32n))) -> Back.next(C.encode.back(C.AuthCleartext{}),C.AuthCleartext{}):
  +small = N.lt_of_le_of_lt(7n,12n,lim,{==},room)
  packet(3,lim,SNil{},B.new(0),C.AuthCleartext{},room,small,small,cap,{==},
    l => t => i => e => _ => span => D.returned(C.Back,l,t,i,e,True{},C.AuthCleartext{},SNil{},span),I.empty(lim,N.lt_of_le_of_lt(3n,12n,lim,{==},room),cap))

def raw_read(+code: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,-build: B.Bytes -> C.Back,own: K.Store<n,u,lim>,
  apply: @+l: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+e: U32 ->
    {C.auth.of(C.auth.form(code),code,K.cur(l,t,i,e,True{})) == C.one(B.Bytes,build,C.rest(K.cur(l,t,i,e,True{}))) : C.Cur & C.Back}) ->
  AuthBody(code,F.octets(n,u),build(K.bytes(n,u)),lim):
  l => t => i => e => src => span =>
    %Equal.sym(C.Cur & C.Back,C.auth.of(C.auth.form(code),code,K.cur(l,t,i,e,True{})),C.one(B.Bytes,build,C.rest(K.cur(l,t,i,e,True{}))),apply(l,t,i,e)) :
      D.Read<C.Back,l,t,e,True{},_,build(K.bytes(n,u)),SNil{}>
    Back.one(B.Bytes,l,t,e,C.rest(K.cur(l,t,i,e,True{})),K.bytes(n,u),build,V.rest(l,t,i,e,True{},n,u,lim,src,own,span))

def raw(+code: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,-build: B.Bytes -> C.Back,+store: K.Store<n,u,lim>,
  room: N.lt(Nat.add(String.length(E.m32(code) ++ F.octets(n,u)),8n),lim),space: N.lt(Nat.add(String.length(E.m32(code) ++ F.octets(n,u)),3n),lim),
  headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),legal: {H.legal(U32.add(Frame.len_of(B.append(C.be32(code),K.bytes(n,u))),4)) == True{} : Bool},
  apply: @+l: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+e: U32 ->
    {C.auth.of(C.auth.form(code),code,K.cur(l,t,i,e,True{})) == C.one(B.Bytes,build,C.rest(K.cur(l,t,i,e,True{}))) : C.Cur & C.Back}) ->
  Back.next(C.auth.enc(code,K.bytes(n,u)),build(K.bytes(n,u))):
  packet(code,lim,F.octets(n,u),K.bytes(n,u),build(K.bytes(n,u)),room,space,headroom,cap,legal,raw_read(code,n,u,lim,build,store,apply),I.pure(n,u,lim,store))

def sasl(+xs: Names.Names(),+lim: Nat,room: N.lt(Nat.add(String.length(E.m32(10) ++ Names.text(xs)),8n),lim),
  space: N.lt(Nat.add(String.length(E.m32(10) ++ Names.text(xs)),3n),lim),area: N.lt(Nat.add(String.length(Names.text(xs)),3n),lim),
  +headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),legal: {H.legal(U32.add(Frame.len_of(B.append(C.be32(10),B.concat(C.names.enc(Names.values(xs))))),4)) == True{} : Bool},
  prep: I.Pieces<C.names.enc(Names.values(xs)),Names.text(xs),lim> & Names.readable(xs,lim)) ->
  Back.next(C.encode.back(C.AuthSASL{Names.values(xs)}),C.AuthSASL{Names.values(xs)}):
  (pieces,proof) = prep
  +s = Names.text(xs)
  -items = C.names.enc(Names.values(xs))
  packet(10,lim,s,B.concat(items),C.AuthSASL{Names.values(xs)},room,space,headroom,cap,legal,
    l => t => i => e => store => span => Back.one(List<&1,B.Bytes>,l,t,e,C.names.dec(K.cur(l,t,i,e,True{})),Names.values(xs),v => C.AuthSASL{v},
      Names.names(xs,l,t,i,e,lim,store,proof,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap,span)),I.concat(items,s,lim,pieces,area,cap))
