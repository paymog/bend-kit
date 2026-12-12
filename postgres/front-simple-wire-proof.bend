import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-front-frame-proof.bend as Phase
import ./decode-front-fields-proof.bend as Decode
import ./front-wire-proof.bend as Fr
import ./encode-image-proof.bend as I
import ./encode-fields-proof.bend as Enc
import ./encode-lanes-proof.bend as E
import ./feed-proof.bend as F
import ./nul-proof.bend as Z
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def sync(+phase: Phase.Mode,+lim: Nat,+room: N.lt(8n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(Phase.mode(phase),C.encode(C.Sync{})) == Some{C.Sync{}} : Maybe<&1,C.Front>}:
  Fr.body(phase,83,lim,C.Sync{},B.new(0),SNil{},room,cap,
    l => t => i => e => _ => span => D.returned(C.Front,l,t,i,e,True{},C.Sync{},SNil{},span),
    I.empty(lim,N.lt_of_le_of_lt(3n,8n,lim,{==},room),cap))

def terminate(+phase: Phase.Mode,+lim: Nat,+room: N.lt(8n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(Phase.mode(phase),C.encode(C.Terminate{})) == Some{C.Terminate{}} : Maybe<&1,C.Front>}:
  Fr.body(phase,88,lim,C.Terminate{},B.new(0),SNil{},room,cap,
    l => t => i => e => _ => span => D.returned(C.Front,l,t,i,e,True{},C.Terminate{},SNil{},span),
    I.empty(lim,N.lt_of_le_of_lt(3n,8n,lim,{==},room),cap))

def ssl(+lim: Nat,+room: N.lt(11n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(0,C.encode(C.SSLRequest{})) == Some{C.SSLRequest{}} : Maybe<&1,C.Front>}:
  Fr.startup(80877103,lim,SNil{},C.SSLRequest{},C.be32(80877103),room,cap,
    l => t => i => e => _ => span => D.returned(C.Front,l,t,i,e,True{},C.SSLRequest{},SNil{},span),
    I.be32(80877103,lim,N.lt_of_le_of_lt(7n,11n,lim,{==},room),cap))

def exec_text(+n: U32,+t: T.Tree<U32>,+max: U32) -> String:
  (F.octets(n,t) ++ C.nul()) ++ E.m32(max)

def execute(+phase: Phase.Mode,+n: U32,+t: T.Tree<U32>,+max: U32,+lim: Nat,+store: K.Store<n,t,lim>,clean: Z.NulFree(F.octets(n,t)),
  room: N.lt(Nat.add(String.length(exec_text(n,t,max)),8n),lim),space: N.lt(Nat.add(String.length(exec_text(n,t,max)),3n),lim),
  name_room: N.lt(Nat.add(U32.to_nat(n),4n),lim),word_room: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(Phase.mode(phase),C.encode(C.Execute{K.bytes(n,t),max})) == Some{C.Execute{K.bytes(n,t),max}} : Maybe<&1,C.Front>}:
  -a = C.cstr.enc(K.bytes(n,t))
  -b = C.be32(max)
  Fr.body(phase,69,lim,C.Execute{K.bytes(n,t),max},B.append(a,b),exec_text(n,t,max),room,cap,
    l => u => i => e => src => span => Decode.execute(Phase.mode(phase),l,u,i,e,n,t,max,lim,src,store,span,clean),
    I.append(a,b,F.octets(n,t) ++ C.nul(),E.m32(max),lim,Enc.cstr(n,t,lim,store,name_room,cap),I.be32(max,lim,word_room,cap),space))
