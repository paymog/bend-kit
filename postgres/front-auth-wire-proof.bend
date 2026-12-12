import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-front-frame-proof.bend as Phase
import ./decode-front-fields-proof.bend as Decode
import ./front-wire-proof.bend as Fr
import ./encode-image-proof.bend as I
import ./encode-fields-proof.bend as Enc
import ./feed-proof.bend as F
import ./nul-proof.bend as Z
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def password(+n: U32,+t: T.Tree<U32>,+lim: Nat,+store: K.Store<n,t,lim>,clean: Z.NulFree(F.octets(n,t)),
  room: N.lt(Nat.add(String.length(F.octets(n,t) ++ C.nul()),8n),lim),
  +field_room: N.lt(Nat.add(U32.to_nat(n),4n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(1,C.encode(C.Password{K.bytes(n,t)})) == Some{C.Password{K.bytes(n,t)}} : Maybe<&1,C.Front>}:
  Fr.body(Phase.PassMode{},112,lim,C.Password{K.bytes(n,t)},C.cstr.enc(K.bytes(n,t)),F.octets(n,t) ++ C.nul(),room,cap,
    len => u => i => end => src => span => Decode.password(len,u,i,end,n,t,lim,src,store,span,clean),
    Enc.cstr(n,t,lim,store,field_room,cap))

def response(+n: U32,+t: T.Tree<U32>,+lim: Nat,+store: K.Store<n,t,lim>,
  room: N.lt(Nat.add(String.length(F.octets(n,t)),8n),lim),cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(3,C.encode(C.SASLResponse{K.bytes(n,t)})) == Some{C.SASLResponse{K.bytes(n,t)}} : Maybe<&1,C.Front>}:
  Fr.body(Phase.ResponseMode{},112,lim,C.SASLResponse{K.bytes(n,t)},K.bytes(n,t),F.octets(n,t),room,cap,
    len => u => i => end => src => span => Decode.response(len,u,i,end,n,t,lim,src,store,span),I.pure(n,t,lim,store))
