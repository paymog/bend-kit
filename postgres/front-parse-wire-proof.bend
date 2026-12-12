import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-front-frame-proof.bend as Phase
import ./front-wire-proof.bend as Fr
import ./encode-image-proof.bend as I
import ./encode-fields-proof.bend as Enc
import ./encode-lanes-proof.bend as E
import ./counted-words-proof.bend as W
import ./feed-proof.bend as F
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cstr(+n: U32,+t: T.Tree<U32>) -> String: F.octets(n,t) ++ C.nul()
def oids(+xs: List<&2,U32>) -> String: E.m16(W.count32(xs)) ++ W.text(True{},xs)
def body(+n: U32,+t: T.Tree<U32>,+q: U32,+u: T.Tree<U32>,+xs: List<&2,U32>) -> String: cstr(n,t) ++ (cstr(q,u) ++ oids(xs))

def parse_result(+l: U32,+t: T.Tree<U32>,+e: U32,-name: B.Bytes,-sql: B.Bytes,+xs: List<&2,U32>,-r: C.Cur & List<&1,U32>,
  read: D.Read<List<&1,U32>,l,t,e,True{},r,W.values(xs),SNil{}>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.parse.c(name,sql,r),C.Parse{name,sql,xs},SNil{}>:
  %W.dup(xs) : D.Read<C.Front,l,t,e,True{},C.fe.parse.c(name,sql,r),C.Parse{name,sql,_},SNil{}>
  D.bind(List<&1,U32>,C.Front,l,t,e,True{},r,W.values(xs),SNil{},z => C.fe.parse.c(name,sql,z),C.Parse{name,sql,C.dup(W.values(xs))},SNil{},read,
    j => s => D.returned(C.Front,l,t,j,e,True{},C.Parse{name,sql,C.dup(W.values(xs))},SNil{},s))

def parse_oids(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-name: B.Bytes,-sql: B.Bytes,+xs: List<&2,U32>,
  store: K.Store<l,t,lim>,width: {U32.to_nat(W.count32(xs)) == W.length(xs) : Nat},narrow: {U32.shrn(W.count32(xs),16n) == 0 : U32},
  plan: W.Plan<True{},xs,lim>,span: K.Span<l,t,i,e,oids(xs)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.parse.c(name,sql,C.list16(~U32,~C.u32s,K.cur(l,t,i,e,True{}))),C.Parse{name,sql,xs},SNil{}>:
  +tail = W.text(True{},xs)
  +next : K.Span<l,t,i,e,E.m16(W.count32(xs)) ++ (tail ++ SNil{})> = (
    %Equal.sym(String,tail ++ SNil{},tail,P.append_nil(tail)) : K.Span<l,t,i,e,E.m16(W.count32(xs)) ++ _>; span)
  parse_result(l,t,e,name,sql,xs,C.list16(~U32,~C.u32s,K.cur(l,t,i,e,True{})),
    W.list_read(~True{},xs,W.count32(xs),lim,l,t,i,e,True{},SNil{},store,width,narrow,next,plan))

def parse_sql(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-name: B.Bytes,+q: U32,+u: T.Tree<U32>,+xs: List<&2,U32>,
  +store: K.Store<l,t,lim>,sql: K.Store<q,u,lim>,clean: Z.NulFree(F.octets(q,u)),width: {U32.to_nat(W.count32(xs)) == W.length(xs) : Nat},
  narrow: {U32.shrn(W.count32(xs),16n) == 0 : U32},plan: W.Plan<True{},xs,lim>,span: K.Span<l,t,i,e,cstr(q,u) ++ oids(xs)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.parse.b(name,C.cstr(K.cur(l,t,i,e,True{}))),C.Parse{name,K.bytes(q,u),xs},SNil{}>:
  D.bind(B.Bytes,C.Front,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),K.bytes(q,u),oids(xs),r => C.fe.parse.b(name,r),C.Parse{name,K.bytes(q,u),xs},SNil{},
    D.cstr(l,t,i,e,True{},q,u,oids(xs),lim,store,sql,span,clean),
    j => v => parse_oids(l,t,j,e,lim,name,K.bytes(q,u),xs,store,width,narrow,plan,v))

def parse_body(+mode: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,+n: U32,+a: T.Tree<U32>,+q: U32,+b: T.Tree<U32>,+xs: List<&2,U32>,
  +store: K.Store<l,t,lim>,name: K.Store<n,a,lim>,sql: K.Store<q,b,lim>,cn: Z.NulFree(F.octets(n,a)),cq: Z.NulFree(F.octets(q,b)),
  width: {U32.to_nat(W.count32(xs)) == W.length(xs) : Nat},narrow: {U32.shrn(W.count32(xs),16n) == 0 : U32},plan: W.Plan<True{},xs,lim>,
  span: K.Span<l,t,i,e,body(n,a,q,b,xs)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.tagged(80,mode,K.cur(l,t,i,e,True{})),C.Parse{K.bytes(n,a),K.bytes(q,b),xs},SNil{}>:
  +s = cstr(q,b) ++ oids(xs)
  D.bind(B.Bytes,C.Front,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),K.bytes(n,a),s,C.fe.parse.a,C.Parse{K.bytes(n,a),K.bytes(q,b),xs},SNil{},
    D.cstr(l,t,i,e,True{},n,a,s,lim,store,name,span,cn),
    j => v => parse_sql(l,t,j,e,lim,K.bytes(n,a),q,b,xs,store,sql,cq,width,narrow,plan,v))

def all32(xs: List<&2,U32>) -> W.fits(True{},xs):
  match xs:
    case Nil{}: Unit{}
    case Con{_,t}: (Unit{},all32(t))

def roundtrip(+phase: Phase.Mode,+lim: Nat,+n: U32,+a: T.Tree<U32>,+q: U32,+b: T.Tree<U32>,+xs: List<&2,U32>,
  +name: K.Store<n,a,lim>,+sql: K.Store<q,b,lim>,cn: Z.NulFree(F.octets(n,a)),cq: Z.NulFree(F.octets(q,b)),
  counts: N.lt(W.length(xs),lim),narrow: {U32.shrn(W.count32(xs),16n) == 0 : U32},
  room: N.lt(Nat.add(String.length(body(n,a,q,b,xs)),8n),lim),space: N.lt(Nat.add(String.length(body(n,a,q,b,xs)),3n),lim),
  name_room: N.lt(Nat.add(U32.to_nat(n),4n),lim),sql_room: N.lt(Nat.add(U32.to_nat(q),4n),lim),
  oid_room: N.lt(Nat.add(String.length(oids(xs)),3n),lim),head_room: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  {C.decode.front(Phase.mode(phase),C.encode(C.Parse{K.bytes(n,a),K.bytes(q,b),xs})) == Some{C.Parse{K.bytes(n,a),K.bytes(q,b),xs}} : Maybe<&1,C.Front>}:
  -x = C.cstr.enc(K.bytes(n,a))
  -y = C.cstr.enc(K.bytes(q,b))
  -z = C.n16(C.be32s(xs))
  +p = cstr(n,a)
  +r = cstr(q,b)
  +s = oids(xs)
  Fr.body(phase,80,lim,C.Parse{K.bytes(n,a),K.bytes(q,b),xs},B.concat([x,y,z]),body(n,a,q,b,xs),room,cap,
    l => t => i => e => src => span => parse_body(Phase.mode(phase),l,t,i,e,lim,n,a,q,b,xs,src,name,sql,cn,cq,W.measured(xs,lim,counts,cap),narrow,W.plan(True{},xs,lim,all32(xs)),span),
    I.concat([x,y,z],body(n,a,q,b,xs),lim,I.cons(x,[y,z],p,r ++ s,lim,Enc.cstr(n,a,lim,name,name_room,cap),
      I.cons(y,[z],r,s,lim,Enc.cstr(q,b,lim,sql,sql_room,cap),I.singleton(z,s,lim,W.image(True{},xs,lim,head_room,oid_room,cap)))),space,cap))
