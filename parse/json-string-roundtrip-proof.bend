import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Projection
import ./json-replay-document-proof.bend as Replay
import ./json-payload-proof.bend as Payload
import ./json-encoder-utf8-proof.bend as Encoder
import ./json-encoder-origin-proof.bend as Origin
import ./json-encoder-render-proof.bend as Render
import ../json/hub-proof.bend as Hub
import ../json/hub/list-proof.bend as Layout
import ../json/hub/value-model.bend as Model
import ../json/size-proof.bend as Size
import ../json/scan-proof.bend as Scan
import ../json/number-scan-proof.bend as Modes
import ../json/value-scan-proof.bend as Depth
import ../encoding/encoding.bend as Encoding
import ../json/hub/validity.bend as Validity
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def text_bridge(+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+dom: Domain.Text(s,lim)) ->
    {Projection.result(Json.parse.bytes(Json.utf8(s))) == J.parse(s) : Maybe<&2,J.Val>}:
  (+scalar,+size) = dom
  Replay.document(s,lim,cap,scalar,size)

def finish_at(+v: J.Val,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+text: Domain.Text(s,lim),-b: Bytes.Bytes,
    +encoded: {Json.utf8(s) == b : Bytes.Bytes},parsed: {Projection.result(Json.parse.bytes(b)) == Some{v} : Maybe<&2,J.Val>}) ->
    {J.parse(Encoding.utf8.decode(b)) == Some{v} : Maybe<&2,J.Val>}:
  %encoded : {J.parse(Encoding.utf8.decode(_)) == Some{v} : Maybe<&2,J.Val>}
  %Equal.sym(String,Encoding.utf8.decode(Json.utf8(s)),s,Payload.readback(s,lim,cap,text)) : {J.parse(_) == Some{v} : Maybe<&2,J.Val>}
  %text_bridge(s,lim,cap,text) : {_ == Some{v} : Maybe<&2,J.Val>}
  %Equal.sym(Bytes.Bytes,Json.utf8(s),b,encoded) : {Projection.result(Json.parse.bytes(_)) == Some{v} : Maybe<&2,J.Val>}
  parsed

def finish(+v: J.Val,-b: Json.Val,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),image: Encoder.Encoded<b,lim>,
    parsed: {Json.parse.bytes(Json.encode.bytes(b)) == Some{b} : Maybe<&1,Json.Val>},
    project: {Projection.value(b) == v : J.Val}) ->
    {J.parse(Encoding.utf8.decode(Json.encode.bytes(b))) == Some{v} : Maybe<&2,J.Val>}:
  Encoder.Encoded{+s,+text,actual} = image
  finish_at(v,s,lim,cap,text,Json.encode.bytes(b),actual,
    (%Equal.sym(Maybe<&1,Json.Val>,Json.parse.bytes(Json.encode.bytes(b)),Some{b},parsed) :
       {Projection.result(_) == Some{v} : Maybe<&2,J.Val>};
     Equal.cong(J.Val,Maybe<&2,J.Val>,x => Some{x},Projection.value(b),v,project)))

def transport(-a: Json.Val,-b: Json.Val,+lim: Nat,eq: {a == b : Json.Val},image: Encoder.Encoded<a,lim>) -> Encoder.Encoded<b,lim>:
  %eq : Encoder.Encoded<_,lim>
  image

def from_rep(+v: J.Val,-b: Json.Val,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +bound: N.lt(Nat.add(Validity.size(b),3n),lim),model: Hub.Rep(b,lim),
    sources: Origin.Sources(b,lim),project: {Projection.value(b) == v : J.Val}) ->
    {J.parse(Encoding.utf8.decode(Json.encode.bytes(b))) == Some{v} : Maybe<&2,J.Val>}:
  match model:
    case Tuple{+m, Tuple{e0, Tuple{valid, Tuple{p0, s0}}}}:
      +shape : {Model.reify(m) == b : Json.Val} = e0
      +payloads : Model.payloads(m) = p0
      +small : Hub.Small(m,lim) = s0
      -a = Model.reify(m)
      +fit : N.lt(Nat.add(Validity.size(a),3n),lim) = (%Equal.sym(Json.Val,a,b,shape) : N.lt(Nat.add(Validity.size(_),3n),lim); bound)
      +xs = Layout.encode(m)
      +n = Scan.len(xs)
      +k = Validity.size(Model.reify(m))
      +le : N.le(n,k) = Hub.lenb(m,True{},lim,cap,small)
      +sz : N.lt(Nat.add(n,3n),lim) = Size.shrink(n,k,lim,le,fit)
      origin : Origin.Sources(a,lim) = Origin.transport(b,a,lim,Equal.sym(Json.Val,a,b,shape),sources)
      encoded : Encoder.Encoded<a,lim> = Encoder.writer(m,lim,cap,payloads,sz,
        Render.render(m,True{},Nil{},lim,cap,small,payloads,origin,Encoder.Utf8Image{SNil{},Unit{},{==}}))
      finish(v,b,lim,cap,transport(a,b,lim,shape,encoded),
        Hub.finish.with(b,lim,(m,shape,valid,payloads,small),cap,bound,Modes.Loose{},value => eq => Depth.loose(value,0)),project)

def roundtrip(+v: J.Val,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+domain: Domain.Valid(v,lim),
    packed: Validity.Valid(J.to_json(v),lim),bound: N.lt(Nat.add(Validity.size(J.to_json(v)),3n),lim)) ->
    {J.parse(Encoding.utf8.decode(Json.encode.bytes(J.to_json(v)))) == Some{v} : Maybe<&2,J.Val>}:
  from_rep(v,J.to_json(v),lim,cap,bound,Hub.bridge(J.to_json(v),lim,packed),
    Origin.value(v,lim,domain),Projection.projection_inverse(v,lim,cap,domain))
