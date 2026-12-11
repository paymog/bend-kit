import Base
import ./pure.bend as D
import ./query-validity-proof.bend as Valid
import ./query-readback-proof.bend as Query
import ./query-pack-proof.bend as Wire
import ./packet-wire-proof.bend as Packet
import ./packet-view-proof.bend as V
import ./response-parse-proof.bend as Parse
import ./name-shape-proof.bend as S
import ./answer-header-proof.bend as Header
import ../bytes/append-proof.bend as P
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../http2/frame-header-proof.bend as H
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Answer(+id: U32,m: Maybe<&1,Bytes.Bytes>) -> Maybe<&2,String>:
  match m:
    case None{}: None{}
    case Some{b}: D.answer(id,b)

def text(+id: U32,+xs: List<&2,String>,+ip: U32) -> String:
  Wire.wire(id,xs,D.response.fixed(),D.response.tail(ip))

def wire.mask(+id: U32,+xs: List<&2,String>,+ip: U32,h: S.Labels(xs)) ->
  {P.mask(text(id,xs,ip)) == SCon{Chr{Bytes.b8(U32.shrn(id,8n))},SCon{Chr{Bytes.b8(id)},Parse.at.flags(xs,ip)}} : String}:
  +a = Wire.fields(xs,D.response.tail(ip))
  Equal.cong(String,String,s => SCon{Chr{Bytes.b8(U32.shrn(id,8n))},SCon{Chr{Bytes.b8(id)},D.response.fixed() ++ s}},
    P.mask(a),Wire.fields(xs,P.mask(D.response.tail(ip))),S.mask.fields(xs,D.response.tail(ip),h))

def end.exact(+s: String,+n: U32,e: {U32.to_nat(n) == Nat.add(String.length(s),0n) : Nat}) -> V.End(n,0,P.mask(s)):
  +len = String.length(s)
  Equal.trans(Nat,String.length(P.mask(s)),len,U32.to_nat(n),P.mask_length(s),
    Equal.sym(Nat,U32.to_nat(n),len,Equal.trans(Nat,U32.to_nat(n),Nat.add(len,0n),len,e,N.add_zero(len))))

def initial(+s: String,+limit: Nat,+bound: N.lt(Nat.add(String.length(s),3n),limit),+fits: N.le(limit,L.pow2(32n))) ->
  V.View(Local.count(s,0),P.from_string(s),0,P.mask(s)):
  +len = String.length(s)
  +small = N.lt_of_le_of_lt(len,Nat.add(len,3n),limit,N.le_add_right(len,3n),bound)
  (end.exact(s,Local.count(s,0),P.count_nat(s,0,limit,fits,Packet.bound.zero(len,limit,small))), P.canonical_reads(s,"",limit,bound,fits))

def bound(+id: U32,+xs: List<&2,String>,+ip: U32,cap: N.le(D.labels.len(xs),254n)) -> N.lt(Nat.add(String.length(text(id,xs,ip)),3n),300n):
  +s = text(id,xs,ip)
  +len = D.labels.len(xs)
  %Equal.sym(Nat,String.length(s),Nat.add(33n,len),Packet.wire.length(id,xs,D.response.fixed(),D.response.tail(ip))) : N.lt(Nat.add(_,3n),300n)
  N.lt_of_le_of_lt(Nat.add(Nat.add(33n,len),3n),290n,300n,
    N.add_le_add_right(Nat.add(33n,len),287n,3n,N.add_le_add_left(len,254n,33n,cap)),{==})

def canonical(+id: U32,+xs: List<&2,String>,+ip: U32,hi: Query.Id16(id),+h: S.Labels(xs),+cap: N.le(D.labels.len(xs),254n)) ->
  {D.answer(id,Bytes.from_string(text(id,xs,ip))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  +s = text(id,xs,ip)
  +len = Local.count(s,0)
  +tree = P.from_string(s)
  %Equal.sym(Bytes.Bytes,Bytes.from_string(s),H.buf(len,tree),Hub.from_string.tree(s)) : {D.answer(id,_) == Some{D.dotted(ip)} : Maybe<&2,String>}
  Parse.run(len,tree,id,xs,ip,hi,h,cap,
    (%wire.mask(id,xs,ip,h) : V.View(len,tree,0,_); initial(s,300n,bound(id,xs,ip,cap),Packet.cap300())))

def accepted(+id: U32,+xs: List<&2,String>,+ip: U32,hi: Query.Id16(id),h: S.Labels(xs),+cap: N.le(D.labels.len(xs),254n)) ->
  {D.answer(id,D.packet.buffer(id,xs,U32.from_nat(Nat.add(33n,D.labels.len(xs))),D.response.fixed(),D.response.tail(ip))) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  +fixed = D.response.fixed()
  +tail = D.response.tail(ip)
  +s = text(id,xs,ip)
  +size = Nat.add(33n,D.labels.len(xs))
  +n = U32.from_nat(size)
  +count = Packet.count(s,size,300n,Packet.cap300(),Packet.bounded(id,xs,fixed,tail,33n,{==},cap,{==}),Packet.wire.length(id,xs,fixed,tail))
  %Equal.sym(Bytes.Bytes,D.packet.buffer(id,xs,n,fixed,tail),Bytes.from_string(s),Packet.packet(id,xs,fixed,tail,n,count)) : {D.answer(id,_) == Some{D.dotted(ip)} : Maybe<&2,String>}
  canonical(id,xs,ip,hi,h,cap)

def roundtrip(+id: U32,+name: String,+ip: U32,hi: Query.Id16(id),+valid: {Valid.Valid(name) == True{} : Bool}) ->
  {Answer(id,D.build_response(id,name,ip)) == Some{D.dotted(ip)} : Maybe<&2,String>}:
  +xs = Valid.labels(name)
  +size = D.labels.len(xs)
  +fits = Nat.is_le(size,254n)
  +ok = D.labels.ok(xs)
  %Equal.sym(Bool,Valid.Valid(name),True{},valid) : {Answer(id,D.response.if(id,xs,size,ip,_)) == Some{D.dotted(ip)} : Maybe<&2,String>}
  accepted(id,xs,ip,hi,S.valid(xs,Header.and.left(ok,fits,valid)),Header.and.right(ok,fits,valid))
