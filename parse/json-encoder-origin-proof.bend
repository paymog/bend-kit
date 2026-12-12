import Base
import ./json.bend as J
import ./json-reference.bend as Projection
import ./json-valid.bend as Domain
import ./json-payload-proof.bend as Payload
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-encoder-utf8-proof.bend as Utf8Image
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-roundtrip-proof.bend as Round
import ../encoding/utf8-read-proof.bend as Read
import ../bytes/append-proof.bend as Byte
import ../json/value-model.bend as Model
import ../json/value-step-proof.bend as Segment
import ../json/scan-proof.bend as Scan
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Source<-b: Bytes.Bytes,-lim: Nat> is Data:
  Source{text: String,domain: Domain.Text(text,lim),packed: {Json.utf8(text) == b : Bytes.Bytes}}

def mask(xs: List<&2,U32>,octets: Model.octets(xs)) -> {Byte.mask(Model.byte.text(xs)) == Model.byte.text(xs) : String}:
  match xs:
    case Nil{}: {==}
    case Con{+c,+tail}:
      (first,rest) = octets
      +raw = Model.byte.text(tail)
      Equal.trans(String,SCon{Chr{Bytes.b8(c)},Byte.mask(raw)},SCon{Chr{c},Byte.mask(raw)},SCon{Chr{c},raw},
        Equal.cong(U32,String,x => SCon{Chr{x},Byte.mask(raw)},Bytes.b8(c),c,first),
        Equal.cong(String,String,x => SCon{Chr{c},x},Byte.mask(raw),raw,mask(tail,rest)))

def codes(xs: List<&2,U32>) -> {Domain.codes(Model.byte.text(xs)) == xs : List<&2,U32>}:
  match xs:
    case Nil{}: {==}
    case Con{+c,+tail}:
      Equal.cong(List<&2,U32>,List<&2,U32>,x => c <> x,Domain.codes(Model.byte.text(tail)),tail,codes(tail))

def strings(+a: String,+b: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    af: N.lt(Nat.add(String.length(a),3n),lim),bf: N.lt(Nat.add(String.length(b),3n),lim),
    am: {Byte.mask(a) == a : String},bm: {Byte.mask(b) == b : String},packed: {Bytes.from_string(a) == Bytes.from_string(b) : Bytes.Bytes}) ->
    {a == b : String}:
  +oa : {Utf8.octets(Bytes.from_string(a)) == a : String} =
    Equal.trans(String,Utf8.octets(Bytes.from_string(a)),Byte.mask(a),a,Read.from_string(a,lim,cap,af),am)
  +ob : {Utf8.octets(Bytes.from_string(b)) == b : String} =
    Equal.trans(String,Utf8.octets(Bytes.from_string(b)),Byte.mask(b),b,Read.from_string(b,lim,cap,bf),bm)
  Equal.trans(String,a,Utf8.octets(Bytes.from_string(a)),b,Equal.sym(String,Utf8.octets(Bytes.from_string(a)),a,oa),
    Equal.trans(String,Utf8.octets(Bytes.from_string(a)),Utf8.octets(Bytes.from_string(b)),b,
      Equal.cong(Bytes.Bytes,String,Utf8.octets,Bytes.from_string(a),Bytes.from_string(b),packed),ob))

def image_at(+xs: List<&2,U32>,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+dom: Domain.Text(s,lim),
    bounded: N.lt(Nat.add(Scan.len(xs),3n),lim),octets: Model.octets(xs),pack: {Json.utf8(s) == Model.pack(xs) : Bytes.Bytes}) -> Utf8Image.Utf8Image<xs>:
  (+valid,+fit) = dom
  +src = Utf8.encode(s)
  +raw = Model.byte.text(xs)
  +bound : N.lt(Nat.add(String.length(raw),3n),lim) = (%Equal.sym(Nat,String.length(raw),Scan.len(xs),Segment.text.len(xs)) : N.lt(Nat.add(_,3n),lim); bounded)
  +eq = Equal.trans(Bytes.Bytes,Bytes.from_string(src),Json.utf8(s),Bytes.from_string(raw),
    Equal.sym(Bytes.Bytes,Json.utf8(s),Bytes.from_string(src),Payload.packed(s,lim,cap,dom)),pack)
  +same = strings(src,raw,lim,cap,fit,bound,Round.mask(s,valid),mask(xs,octets),eq)
  Utf8Image.Utf8Image{s,valid,Equal.trans(List<&2,U32>,Domain.codes(src),Domain.codes(raw),xs,
    Equal.cong(String,List<&2,U32>,Domain.codes,src,raw,same),codes(xs))}

def image(+xs: List<&2,U32>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),bounded: N.lt(Nat.add(Scan.len(xs),3n),lim),octets: Model.octets(xs),
    original: Source<Model.pack(xs),lim>) -> Utf8Image.Utf8Image<xs>:
  Source{+s,+dom,pack} = original
  image_at(xs,s,lim,cap,dom,bounded,octets,pack)

def Sources(v: Json.Val,+lim: Nat) -> Data:
  match v:
    case Json.Num{b}: Source<b,lim>
    case Json.Str{b}: Source<b,lim>
    case Json.Arr{Nil{}}: Unit
    case Json.Arr{Con{x,xs}}: +Sigma<Sources(x,lim),_ => Sources(Json.Arr{xs},lim)>
    case Json.Obj{Nil{}}: Unit
    case Json.Obj{Con{(k,v),xs}}: +Sigma<Source<k,lim>,_ => +Sigma<Sources(v,lim),_ => Sources(Json.Obj{xs},lim)>>
    case _: Unit

def prepend(-x: Json.Val,tail: Json.Val,+lim: Nat,head: Sources(x,lim),rest: Sources(tail,lim)) -> Sources(J.to_json.cons(x,tail),lim):
  match tail:
    case Json.Arr{Nil{}}: (head,rest)
    case Json.Arr{Con{y,ys}}: (head,rest)
    case Json.Null{}: Unit{}
    case Json.Flag{_}: Unit{}
    case Json.Num{_}: Unit{}
    case Json.Str{_}: Unit{}
    case Json.Obj{_}: Unit{}

def prepare(v: J.Val,acc: Projection.Fields()) -> Json.Val:
  match v:
    case J.Obj{m}: Json.Obj{Projection.emit(m,acc)}
    case J.Null{}: Json.Null{}
    case J.Flag{b}: Json.Flag{b}
    case J.Num{s}: Json.Num{Json.utf8(s)}
    case J.Str{s}: Json.Str{Json.utf8(s)}
    case J.Arr{xs}: J.to_json(J.Arr{xs})

def prepared(v: J.Val,-acc: Projection.Fields()) -> {prepare(v,acc) == J.to_json.go(v,acc) : Json.Val}:
  match v:
    case J.Obj{+m}:
      Equal.sym(Json.Val,J.to_json.go(J.Obj{m},acc),Json.Obj{Projection.emit(m,acc)},Projection.output(m,acc))
    case J.Null{}: {==}
    case J.Flag{_}: {==}
    case J.Num{_}: {==}
    case J.Str{_}: {==}
    case J.Arr{Nil{}}: {==}
    case J.Arr{Con{_,_}}: {==}

def transport(-a: Json.Val,-b: Json.Val,+lim: Nat,eq: {a == b : Json.Val},source: Sources(a,lim)) -> Sources(b,lim):
  %eq : Sources(_,lim)
  source

def from_value(v: J.Val,+lim: Nat,-acc: List<&1,Bytes.Bytes & Json.Val>,dom: Domain.Valid(v,lim),
    rest: Sources(Json.Obj{acc},lim)) -> Sources(prepare(v,acc),lim):
  match v:
    case J.Null{}: Unit{}
    case J.Flag{_}: Unit{}
    case J.Num{+s}: Source{s,dom,{==}}
    case J.Str{+s}: Source{s,dom,{==}}
    case J.Arr{Nil{}}: Unit{}
    case J.Arr{Con{+x,+xs}}:
      (one,more) = dom
      prepend(J.to_json(x),J.to_json(J.Arr{xs}),lim,
        transport(prepare(x,Nil{}),J.to_json(x),lim,prepared(x,Nil{}),from_value(x,lim,Nil{},one,Unit{})),
        from_value(J.Arr{xs},lim,Nil{},more,Unit{}))
    case J.Obj{MTip{}}: rest
    case J.Obj{MLeaf{+k,+x}}:
      (key,child) = dom
      (Source{k,key,{==}},transport(prepare(x,Nil{}),J.to_json(x),lim,prepared(x,Nil{}),from_value(x,lim,Nil{},child,Unit{})),rest)
    case J.Obj{MNode{_,+lo,+hi}}:
      (_,left,right) = dom
      from_value(J.Obj{lo},lim,Projection.emit(hi,acc),left,from_value(J.Obj{hi},lim,acc,right,rest))

def value(+v: J.Val,+lim: Nat,dom: Domain.Valid(v,lim)) -> Sources(J.to_json(v),lim):
  transport(prepare(v,Nil{}),J.to_json(v),lim,prepared(v,Nil{}),from_value(v,lim,Nil{},dom,Unit{}))
