import Base
import ./json-valid.bend as Domain
import ./json-input-cursor-proof.bend as Input
import ./json-payload-proof.bend as Payload
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../regex/utf8-input-proof.bend as Text
import ../json/structure-proof.bend as Tree
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import ../json/hub/list-proof.bend as Layout
import ../json/hub/value-model.bend as Packed
import ../json/hub/writer-proof.bend as Writer
import ../json/hub/encoder-proof.bend as Encoder
import ../json/hub/grow-proof.bend as Grow
import ../json/hub/size-proof.bend as Size
import ../json/value-step-proof.bend as Seg
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Utf8Image<-xs: List<&2,U32>> is Data:
  Utf8Image{source: String,scalars: Utf8.scalars(source),wire: {Wire.bytes(source) == xs : List<&2,U32>}}

def scalars_append(a: String,+b: String,pa: Utf8.scalars(a),pb: Utf8.scalars(b)) -> Utf8.scalars(a ++ b):
  match a:
    case SNil{}: pb
    case SCon{Chr{+c},+tail}:
      (head,rest) = pa
      (head,scalars_append(tail,b,rest,pb))

def codes_append(a: String,+b: String) -> {Domain.codes(a ++ b) == List.append(&2,U32,Domain.codes(a),Domain.codes(b)) : List<&2,U32>}:
  match a:
    case SNil{}: {==}
    case SCon{Chr{+c},+tail}:
      Equal.cong(List<&2,U32>,List<&2,U32>,xs => c <> xs,Domain.codes(tail ++ b),List.append(&2,U32,Domain.codes(tail),Domain.codes(b)),codes_append(tail,b))

def bytes_append(+a: String,+b: String) -> {Wire.bytes(a ++ b) == List.append(&2,U32,Wire.bytes(a),Wire.bytes(b)) : List<&2,U32>}:
  +left = Utf8.encode(a)
  +right = Utf8.encode(b)
  %Equal.sym(String,Utf8.encode(a ++ b),left ++ right,Text.encode.append(a,b)) :
    {Domain.codes(_) == List.append(&2,U32,Wire.bytes(a),Wire.bytes(b)) : List<&2,U32>}
  codes_append(left,right)

def concat(+xs: List<&2,U32>,+ys: List<&2,U32>,left: Utf8Image<xs>,right: Utf8Image<ys>) -> Utf8Image<List.append(&2,U32,xs,ys)>:
  Utf8Image{+a,av,ae} = left
  Utf8Image{+b,bv,be} = right
  +l = Wire.bytes(a)
  +r = Wire.bytes(b)
  +join = Equal.trans(List<&2,U32>,Wire.bytes(a ++ b),List.append(&2,U32,l,r),List.append(&2,U32,xs,ys),bytes_append(a,b),
    Equal.trans(List<&2,U32>,List.append(&2,U32,l,r),List.append(&2,U32,xs,r),List.append(&2,U32,xs,ys),
      Equal.cong(List<&2,U32>,List<&2,U32>,p => List.append(&2,U32,p,r),l,xs,ae),
      Equal.cong(List<&2,U32>,List<&2,U32>,p => List.append(&2,U32,xs,p),r,ys,be)))
  Utf8Image{a ++ b,scalars_append(a,b,av,bv),join}

def move(+a: List<&2,U32>,+b: List<&2,U32>,form: {a == b : List<&2,U32>},im: Utf8Image<a>) -> Utf8Image<b>:
  %form : Utf8Image<_>
  im

def ascii(+c: U32,+xs: List<&2,U32>,+small: {U32.is_lt(c,128) == True{} : Bool},valid: Utf8.scalar(c),image: Utf8Image<xs>) -> Utf8Image<c <> xs>:
  Utf8Image{+s,scalars,wire} = image
  +raw : String = SCon{Chr{c},s}
  +proof : {Wire.bytes(raw) == c <> xs : List<&2,U32>} =
    (%Equal.sym(Bool,U32.is_lt(c,128),True{},small) : {Domain.codes(Utf8.point(_,c,Utf8.encode(s))) == c <> xs : List<&2,U32>};
      Equal.cong(List<&2,U32>,List<&2,U32>,ys => c <> ys,Wire.bytes(s),xs,wire))
  Utf8Image{raw,(valid,scalars),proof}

type Encoded<-v: Json.Val,-lim: Nat> is Type:
  Encoded{source: String,domain: Domain.Text(source,lim),packed: {Json.utf8(source) == Json.encode.bytes(v) : Bytes.Bytes}}

def writer(+m: Tree.Value,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+pay: Packed.payloads(m),
    +size: N.lt(Nat.add(Scan.len(Layout.encode(m)),3n),lim),image: Utf8Image<Layout.encode(m)>) -> Encoded<Packed.reify(m),lim>:
  Utf8Image{+s,+valid,+wire} = image
  +xs = Layout.encode(m)
  +octets = Utf8.encode(s)
  +raw = Model.byte.text(xs)
  +fit : N.lt(Nat.add(String.length(octets),3n),lim) =
    (%Input.code_count(octets) : N.lt(Nat.add(_,3n),lim);
      %Equal.sym(List<&2,U32>,Wire.bytes(s),xs,wire) : N.lt(Nat.add(Scan.len(_),3n),lim); size)
  +fit_raw : N.lt(Nat.add(String.length(raw),3n),lim) =
    (%Equal.sym(Nat,String.length(raw),Scan.len(xs),Seg.text.len(xs)) : N.lt(Nat.add(_,3n),lim); size)
  +form : {raw == octets : String} =
    (%wire : {Model.byte.text(_) == octets : String}; Payload.byte_text(octets))
  -written = Json.w.done(Writer.feed(xs,Json.w.new()))
  +to_model : {written == Bytes.from_string(raw) : Bytes.Bytes} = Grow.written(xs,Size.octets.render(m,True{},Nil{},pay,Unit{}),lim,fit_raw,cap)
  +to_runtime : {written == Json.encode.bytes(Packed.reify(m)) : Bytes.Bytes} = Encoder.output(m,lim,cap,Size.inputs.of(m,True{},Nil{},lim,pay,size))
  +link : {Json.utf8(s) == Json.encode.bytes(Packed.reify(m)) : Bytes.Bytes} =
    Equal.trans(Bytes.Bytes,Json.utf8(s),Bytes.from_string(octets),Json.encode.bytes(Packed.reify(m)),Payload.packed(s,lim,cap,(valid,fit)),
    Equal.trans(Bytes.Bytes,Bytes.from_string(octets),written,Json.encode.bytes(Packed.reify(m)),
      (%form : {Bytes.from_string(_) == written : Bytes.Bytes}; Equal.sym(Bytes.Bytes,written,Bytes.from_string(raw),to_model)),to_runtime))
  Encoded{s,(valid,fit),link}
