import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as R
import ./decode-front-frame-proof.bend as Phase
import ./front-wire-proof.bend as Fr
import ./encode-image-proof.bend as I
import ./encode-fields-proof.bend as Enc
import ./encode-value-proof.bend as W
import ./feed-proof.bend as F
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def message(close: Bool,+k: U32,name: B.Bytes) -> C.Front:
  match close:
    case True{}: C.CloseMsg{k,name}
    case False{}: C.Describe{k,name}

def flag(+k: U32) -> Bool: Bool.or(U32.is_eq(k,83),U32.is_eq(k,80))
def wire(+k: U32,+n: U32,+t: T.Tree<U32>) -> String: W.one(k) ++ (F.octets(n,t) ++ C.nul())

def finish_at(close: Bool,+k: U32,+l: U32,+t: T.Tree<U32>,+j: U32,+e: U32,-name: B.Bytes,
  valid: {flag(k) == True{} : Bool},span: K.Span<l,t,j,e,SNil{}>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.kind(close,k,(K.cur(l,t,j,e,True{}),name)),message(close,k,name),SNil{}>:
  match close:
    case True{}:
      %Equal.sym(Bool,flag(k),True{},valid) : D.Read<C.Front,l,t,e,True{},(C.need(_,K.cur(l,t,j,e,True{})),C.CloseMsg{k,name}),C.CloseMsg{k,name},SNil{}>
      D.returned(C.Front,l,t,j,e,True{},C.CloseMsg{k,name},SNil{},span)
    case False{}:
      %Equal.sym(Bool,flag(k),True{},valid) : D.Read<C.Front,l,t,e,True{},(C.need(_,K.cur(l,t,j,e,True{})),C.Describe{k,name}),C.Describe{k,name},SNil{}>
      D.returned(C.Front,l,t,j,e,True{},C.Describe{k,name},SNil{},span)
def finish(close: Bool,+k: U32,+l: U32,+t: T.Tree<U32>,+e: U32,-name: B.Bytes,-r: C.Cur & B.Bytes,
  valid: {flag(k) == True{} : Bool},read: D.Read<B.Bytes,l,t,e,True{},r,name,SNil{}>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.kind(close,k,r),message(close,k,name),SNil{}>:
  D.Read{+j,step,span} = read
  %Equal.sym(C.Cur & B.Bytes,r,(K.cur(l,t,j,e,True{}),name),step) : D.Read<C.Front,l,t,e,True{},C.fe.kind(close,k,_),message(close,k,name),SNil{}>
  finish_at(close,k,l,t,j,e,name,valid,span)


def decode(+close: Bool,+k: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,
  +src: K.Store<l,t,lim>,dst: K.Store<n,u,lim>,clean: Z.NulFree(F.octets(n,u)),valid: {flag(k) == True{} : Bool},
  narrow: {B.b8(k) == k : U32},span: K.Span<l,t,i,e,wire(k,n,u)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.kind.a(close,C.uint(K.cur(l,t,i,e,True{}),1)),message(close,k,K.bytes(n,u)),SNil{}>:
  +s = F.octets(n,u) ++ C.nul()
  -r = C.uint(K.cur(l,t,i,e,True{}),1)
  D.bind(U32,C.Front,l,t,e,True{},r,k,s,x => C.fe.kind.a(close,x),message(close,k,K.bytes(n,u)),SNil{},
    (%narrow : D.Read<U32,l,t,e,True{},r,_,s>; R.u8(l,t,i,e,True{},s,lim,k,src,span)),
    j => q => finish(close,k,l,t,e,K.bytes(n,u),C.cstr(K.cur(l,t,j,e,True{})),valid,
      D.cstr(l,t,j,e,True{},n,u,SNil{},lim,src,dst,D.transport(l,t,j,e,s,s ++ SNil{},Equal.sym(String,s ++ SNil{},s,P.append_nil(s)),q),clean)))

def image(+k: U32,+n: U32,+t: T.Tree<U32>,+lim: Nat,store: K.Store<n,t,lim>,
  room: N.lt(Nat.add(String.length(wire(k,n,t)),3n),lim),name_room: N.lt(Nat.add(U32.to_nat(n),4n),lim),byte_room: N.lt(4n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<B.append(C.byte1(k),C.cstr.enc(K.bytes(n,t))),wire(k,n,t),lim>:
  I.append(C.byte1(k),C.cstr.enc(K.bytes(n,t)),W.one(k),F.octets(n,t) ++ C.nul(),lim,
    I.byte(k,lim,byte_room,cap),Enc.cstr(n,t,lim,store,name_room,cap),room)

def roundtrip(close: Bool,+phase: Phase.Mode,+k: U32,+n: U32,+t: T.Tree<U32>,+lim: Nat,+store: K.Store<n,t,lim>,
  clean: Z.NulFree(F.octets(n,t)),valid: {flag(k) == True{} : Bool},narrow: {B.b8(k) == k : U32},
  room: N.lt(Nat.add(String.length(wire(k,n,t)),8n),lim),encoded: I.Encoded<B.append(C.byte1(k),C.cstr.enc(K.bytes(n,t))),wire(k,n,t),lim>,cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(Phase.mode(phase),C.encode(message(close,k,K.bytes(n,t)))) == Some{message(close,k,K.bytes(n,t))} : Maybe<&1,C.Front>}:
  match close:
    case True{}:
      Fr.body(phase,67,lim,C.CloseMsg{k,K.bytes(n,t)},B.append(C.byte1(k),C.cstr.enc(K.bytes(n,t))),wire(k,n,t),room,cap,
        l => u => i => e => src => span => decode(True{},k,l,u,i,e,n,t,lim,src,store,clean,valid,narrow,span),encoded)
    case False{}:
      Fr.body(phase,68,lim,C.Describe{k,K.bytes(n,t)},B.append(C.byte1(k),C.cstr.enc(K.bytes(n,t))),wire(k,n,t),room,cap,
        l => u => i => e => src => span => decode(False{},k,l,u,i,e,n,t,lim,src,store,clean,valid,narrow,span),encoded)
