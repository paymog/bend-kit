import Base
import ./pure.bend as D
import ./query-validity-proof.bend as Valid
import ./query-pack-proof.bend as Wire
import ./packet-wire-proof.bend as Packet
import ./query-text-proof.bend as Text
import ./name-shape-proof.bend as S
import ./answer-header-proof.bend as H
import ../bits/field-proof.bend as F
import ../bytes/word-proof.bend as W
import ../bytes/append-proof.bend as P
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Id16(+id: U32) -> Data:
  {U32.is_lt(U32.shrn(id,8n),256) == True{} : Bool}

def id.read(+id: U32, h: Id16(id)) -> {U32.or(U32.shln(Bytes.b8(U32.shrn(id,8n)),8n),Bytes.b8(id)) == id : U32}:
  %Equal.sym(U32,Bytes.b8(U32.shrn(id,8n)),U32.shrn(id,8n),W.and255_small(U32.shrn(id,8n),h)) :
    {U32.or(U32.shln(_,8n),Bytes.b8(id)) == id : U32}
  %F.high_field(8,id,{==}) : {U32.or(U32.shln(U32.shrn(id,8n),8n),_) == id : U32}
  F.u32_recombine_right(8n,24n,id,{==})

def Read(m: Maybe<&1,Bytes.Bytes>) -> Maybe<&2,D.Question>:
  match m:
    case None{}: None{}
    case Some{packet}: D.read_query(packet)

def zero.drop(s: String) -> {String.drop(s,0n) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{h,t}: {==}

def starts(s: String) -> {String.starts_with(D.query.fixed() ++ s,D.query.fixed()) == True{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{h,t}: {==}

def text.path(+id: U32, +xs: List<&2,String>, h: Id16(id), +labels: S.Labels(xs), cap: N.le(D.labels.len(xs),254n)) ->
  {D.query.read.text(P.mask(Wire.wire(id,xs,D.query.fixed(),D.query.tail()))) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}:
  +body = Wire.fields(xs,D.query.tail())
  +masked = P.mask(body)
  +rid = U32.or(U32.shln(Bytes.b8(U32.shrn(id,8n)),8n),Bytes.b8(id))
  %Equal.sym(U32,rid,id,id.read(id,h)) :
    {D.query.read.body(_,D.query.fixed() ++ masked,String.starts_with(D.query.fixed() ++ masked,D.query.fixed())) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}
  %Equal.sym(Bool,String.starts_with(D.query.fixed() ++ masked,D.query.fixed()),True{},starts(masked)) :
    {D.query.read.body(id,D.query.fixed() ++ masked,_) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}
  %Equal.sym(String,String.drop(masked,0n),masked,zero.drop(masked)) :
    {D.query.read.result(id,D.query.read.labels(128n,_)) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}
  %Equal.sym(String,masked,body,S.mask.fields(xs,D.query.tail(),labels)) :
    {D.query.read.result(id,D.query.read.labels(128n,_)) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}
  Equal.cong(Maybe<&2,List<&2,String>>,Maybe<&2,D.Question>,ls => D.query.read.result(id,ls),D.query.read.labels(128n,body),Some{xs},
    Text.decode.labels(128n,xs,labels,N.lt_of_le_of_lt(S.twice(xs),254n,256n,N.le_trans(S.twice(xs),D.labels.len(xs),254n,S.twice.le(xs,labels),cap),{==})))

def size.fit(+n: Nat, h: N.le(n,254n)) -> N.le(Nat.add(17n,n),271n):
  N.add_le_add_left(n,254n,17n,h)

def bound271(+n: Nat, +h: N.le(n,271n)) -> {U32.is_le(U32.from_nat(n),271) == True{} : Bool}:
  +v = U32.from_nat(n)
  %Equal.sym(Bool,U32.is_le(v,271),Nat.is_le(U32.to_nat(v),271n),L.u32_is_le_nat(v,271)) : {_ == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(v),n,L.u32_to_from_nat(n,N.lt_of_lt_of_le(n,300n,L.pow2(32n),N.lt_of_le_of_lt(n,271n,300n,h,{==}),Packet.cap300()))) : N.le(_,271n)
  h

def view(+id: U32, +xs: List<&2,String>, +n: U32, fit: {U32.is_le(n,271) == True{} : Bool},
  b: {D.query.buffer(id,xs,n) == Bytes.from_string(Wire.wire(id,xs,D.query.fixed(),D.query.tail())) : Bytes.Bytes},
  text: {Bytes.to_string(Bytes.from_string(Wire.wire(id,xs,D.query.fixed(),D.query.tail()))) == P.mask(Wire.wire(id,xs,D.query.fixed(),D.query.tail())) : String},
  read: {D.query.read.text(P.mask(Wire.wire(id,xs,D.query.fixed(),D.query.tail()))) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}) ->
  {D.read_query(D.query.buffer(id,xs,n)) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}:
  -packet = D.query.buffer(id,xs,n)
  +s = Wire.wire(id,xs,D.query.fixed(),D.query.tail())
  %Equal.sym(Bool,U32.is_le(n,271),True{},fit) : {D.query.read.packet(_,packet) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}
  %Equal.sym(Bytes.Bytes,packet,Bytes.from_string(s),b) : {D.query.read.text(Bytes.to_string(_)) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}
  %Equal.sym(String,Bytes.to_string(Bytes.from_string(s)),P.mask(s),text) : {D.query.read.text(_) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}
  read

def wire.cap(+id: U32, +xs: List<&2,String>, cap: N.le(D.labels.len(xs),254n)) ->
  N.lt(Nat.add(String.length(Wire.wire(id,xs,D.query.fixed(),D.query.tail())),3n),300n):
  +n = D.labels.len(xs)
  +s = Wire.wire(id,xs,D.query.fixed(),D.query.tail())
  %Equal.sym(Nat,String.length(s),Nat.add(17n,n),Packet.wire.length(id,xs,D.query.fixed(),D.query.tail())) : N.lt(Nat.add(_,3n),300n)
  N.lt_of_le_of_lt(Nat.add(Nat.add(17n,n),3n),274n,300n,N.add_le_add_right(Nat.add(17n,n),271n,3n,size.fit(n,cap)),{==})

def read.buffer(+id: U32,+xs: List<&2,String>, hi: Id16(id), labels: S.Labels(xs), +cap: N.le(D.labels.len(xs),254n)) ->
  {D.read_query(D.query.buffer(id,xs,U32.from_nat(Nat.add(17n,D.labels.len(xs))))) == D.query.read.result(id,Some{xs}) : Maybe<&2,D.Question>}:
  +fixed = D.query.fixed()
  +last = D.query.tail()
  +total = Nat.add(17n,D.labels.len(xs))
  +s = Wire.wire(id,xs,fixed,last)
  +n = U32.from_nat(total)
  view(id,xs,n,bound271(total,size.fit(D.labels.len(xs),cap)),
    Packet.packet(id,xs,fixed,last,n,Packet.count(s,total,300n,Packet.cap300(),Packet.bounded(id,xs,fixed,last,17n,{==},cap,{==}),Packet.wire.length(id,xs,fixed,last))),
    Packet.read.text(s,300n,wire.cap(id,xs,cap),Packet.cap300()),text.path(id,xs,hi,labels,cap))

def nonempty(xs: List<&2,String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{l,t}: True{}

def missing(e: {Nil{} == [""] : List<&2,String>}) -> Empty:
  B.false_ne_true(Equal.cong(List<&2,String>, Bool, xs => nonempty(xs), Nil{}, [""], e))

def result.name(+id: U32, +name: String, +xs: List<&2,String>, nonempty: {xs == Text.split.wrap(xs) : List<&2,String>}, h: {D.name.join(xs) == name : String}) ->
  {D.query.read.result(id,Some{xs}) == Some{D.Question{id,name}} : Maybe<&2,D.Question>}:
  match xs:
    case Nil{}:
      Empty.absurd({None{} == Some{D.Question{id,name}} : Maybe<&2,D.Question>}, missing(nonempty))
    case Con{l,t}: Equal.cong(String,Maybe<&2,D.Question>,a => Some{D.Question{id,a}}, D.name.join(Con{l,t}),name,h)

def roundtrip(+id: U32, +name: String, hi: Id16(id), +ok: {Valid.Valid(name) == True{} : Bool}) ->
  {Read(D.query(id,name)) == Some{D.Question{id,D.strip_dot(name)}} : Maybe<&2,D.Question>}:
  +xs = Valid.labels(name)
  +norm = D.strip_dot(name)
  +size = D.labels.len(xs)
  +fit = Nat.is_le(size,254n)
  +accepted = D.labels.ok(xs)
  +ls = S.valid(xs,H.and.left(accepted,fit,ok))
  +cap = H.and.right(accepted,fit,ok)
  +n = U32.from_nat(Nat.add(17n,size))
  %Equal.sym(Bool,Valid.Valid(name),True{},ok) : {Read(D.query.if(id,xs,size,_)) == Some{D.Question{id,norm}} : Maybe<&2,D.Question>}
  Equal.trans(Maybe<&2,D.Question>,D.read_query(D.query.buffer(id,xs,n)),D.query.read.result(id,Some{xs}),Some{D.Question{id,norm}},
    read.buffer(id,xs,hi,ls,cap),result.name(id,norm,xs,Text.split.cons(norm),Text.join.split(norm)))
