import Base
import ./json.bend as Json
import ./list-proof.bend as Wire
import ./structure-proof.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def byte.text(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case c <> tail:
      SCon{Chr{c}, byte.text(tail)}

def pack(xs: List<&2, U32>) -> Bytes.Bytes:
  Bytes.from_string(byte.text(xs))

def array.cons(h: Json.Val, t: Json.Val) -> Json.Val:
  match t:
    case Json.Arr{items}:
      Json.Arr{h <> items}
    case _:
      t

def object.cons(k: Bytes.Bytes, h: Json.Val, t: Json.Val) -> Json.Val:
  match t:
    case Json.Obj{fields}:
      Json.Obj{(k, h) <> fields}
    case _:
      t

def reify(v: Tree.Value) -> Json.Val:
  match v:
    case Tree.Leaf{Tree.SNull{}}:
      Json.Null{}
    case Tree.Leaf{Tree.SFlag{b}}:
      Json.Flag{b}
    case Tree.Leaf{Tree.SNumber{s}}:
      Json.Num{pack(s)}
    case Tree.Leaf{Tree.SText{s}}:
      Json.Str{pack(s)}
    case Tree.ArrayOf{Nil{}}:
      Json.Arr{Nil{}}
    case Tree.ArrayOf{h <> t}:
      array.cons(reify(h), reify(Tree.ArrayOf{t}))
    case Tree.ObjectOf{Nil{}}:
      Json.Obj{Nil{}}
    case Tree.ObjectOf{Tree.Field{k, h} <> t}:
      object.cons(pack(k), reify(h), reify(Tree.ObjectOf{t}))

def octets(xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case +c <> tail:
      Sigma<&2, &2, {Bytes.b8(c) == c : U32}, h => octets(tail)>

def width(cp: Json.Cp) -> U32:
  match cp:
    case Json.Cp{c, n}:
      n

# UTF-8, independently of quoting: ASCII or a shortest scalar sequence. The
# equations name the same lead octets that the shipped RFC 3629 decoder checks.
type Utf8<-xs: List<&2, U32>> is Data:
  Utf8End{end: {xs == Nil{} : List<&2, U32>}}
  Utf8One{b: U32, tail: List<&2, U32>, form: {xs == b <> tail : List<&2, U32>}, ascii: {U32.is_lt(b, 128) == True{} : Bool}, rest: Utf8<tail>}
  Utf8Two{a: U32, b: U32, tail: List<&2, U32>, form: {xs == a <> b <> tail : List<&2, U32>}, valid: {width(Json.utf8.n(a, b, 256, 256)) == 2 : U32}, rest: Utf8<tail>}
  Utf8Three{a: U32, b: U32, c: U32, tail: List<&2, U32>, form: {xs == a <> b <> c <> tail : List<&2, U32>}, valid: {width(Json.utf8.n(a, b, c, 256)) == 3 : U32}, rest: Utf8<tail>}
  Utf8Four{a: U32, b: U32, c: U32, d: U32, tail: List<&2, U32>, form: {xs == a <> b <> c <> d <> tail : List<&2, U32>}, valid: {width(Json.utf8.n(a, b, c, d)) == 4 : U32}, rest: Utf8<tail>}

def Text.valid(-xs: List<&2, U32>) -> Data:
  Sigma<&2, &2, octets(xs), h => Utf8<xs>>

def payloads(v: Tree.Value) -> Data:
  match v:
    case Tree.Leaf{Tree.SText{s}}:
      Text.valid(s)
    case Tree.Leaf{Tree.SNumber{s}}:
      octets(s)
    case Tree.Leaf{l}:
      Unit
    case Tree.ArrayOf{Nil{}}:
      Unit
    case Tree.ArrayOf{h <> t}:
      Sigma<&2, &2, payloads(h), x => payloads(Tree.ArrayOf{t})>
    case Tree.ObjectOf{Nil{}}:
      Unit
    case Tree.ObjectOf{Tree.Field{k, h} <> t}:
      Sigma<&2, &2, Text.valid(k), x => Sigma<&2, &2, payloads(h), y => payloads(Tree.ObjectOf{t})>>

def Encodable(-v: Json.Val) -> Type:
  &model: Tree.Value -> {reify(model) == v : Json.Val} & Wire.Value.valid(model) & payloads(model) & MNat.lt(List.length(&2, U32, Wire.encode(model)), 2147483648n)
