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
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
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

def initial_text(+n: U32,+t: T.Tree<U32>,+m: U32,+u: T.Tree<U32>) -> String:
  (F.octets(n,t) ++ C.nul()) ++ (E.m32(m) ++ F.octets(m,u))

def initial(+n: U32,+t: T.Tree<U32>,+m: U32,+u: T.Tree<U32>,+lim: Nat,+mech: K.Store<n,t,lim>,+data: K.Store<m,u,lim>,
  clean: Z.NulFree(F.octets(n,t)),nonnull: {U32.is_eq(m,4294967295) == False{} : Bool},
  room: N.lt(Nat.add(String.length(initial_text(n,t,m,u)),8n),lim),space: N.lt(Nat.add(String.length(initial_text(n,t,m,u)),3n),lim),
  mech_room: N.lt(Nat.add(U32.to_nat(n),4n),lim),data_room: N.lt(Nat.add(U32.to_nat(m),7n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(2,C.encode(C.SASLInitial{K.bytes(n,t),K.bytes(m,u)})) == Some{C.SASLInitial{K.bytes(n,t),K.bytes(m,u)}} : Maybe<&1,C.Front>}:
  +prefix = F.octets(n,t) ++ C.nul()
  +tail = F.octets(m,u)
  +s = initial_text(n,t,m,u)
  -a = C.cstr.enc(K.bytes(n,t))
  -b = C.value(Some{K.bytes(m,u)})
  Fr.body(Phase.InitialMode{},112,lim,C.SASLInitial{K.bytes(n,t),K.bytes(m,u)},B.append(a,b),s,room,cap,
    l => v => i => e => src => span => Decode.sasl_initial(l,v,i,e,n,t,m,u,lim,src,mech,data,clean,nonnull,
      D.transport(l,v,i,e,s,prefix ++ (E.m32(m) ++ (tail ++ SNil{})),
        Equal.cong(String,String,z => prefix ++ (E.m32(m) ++ z),tail,tail ++ SNil{},Equal.sym(String,tail ++ SNil{},tail,P.append_nil(tail))),span)),
    I.append(a,b,prefix,E.m32(m) ++ tail,lim,Enc.cstr(n,t,lim,mech,mech_room,cap),Enc.some(m,u,lim,data,data_room,cap),space))
