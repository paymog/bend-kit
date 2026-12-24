import Base
import ./json.bend as Json
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./last-field.bend as Lookup
import ./value-model.bend as Model
import ./number-proof.bend as Num
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Values that encode and parse back
# ---------------------------------
# A string or key holds the packed octets of valid UTF-8 (RFC 3629), and a
# number holds the packed octets of an RFC 8259 §6 number. Each payload has
# fewer than limit - 3 octets.

def Text(b: Bytes.Bytes, +limit: Nat) -> Type:
  &xs: List<&2, U32> -> {Model.pack(xs) == b : Bytes.Bytes} & Model.Text.valid(xs) & MNat.lt(Nat.add(List.length(&2, U32, xs), 3n), limit)

def Number(b: Bytes.Bytes, +limit: Nat) -> Type:
  &xs: List<&2, U32> -> {Model.pack(xs) == b : Bytes.Bytes} & Model.octets(xs) & Num.valid(xs, 0) & MNat.lt(Nat.add(List.length(&2, U32, xs), 3n), limit)

def Valid(v: Json.Val, +limit: Nat) -> Type:
  match v:
    case Json.Null{}:
      Unit
    case Json.Flag{on}:
      Unit
    case Json.Num{s}:
      Number(s, limit)
    case Json.Str{s}:
      Text(s, limit)
    case Json.Arr{Nil{}}:
      Unit
    case Json.Arr{h <> t}:
      Valid(h, limit) & Valid(Json.Arr{t}, limit)
    case Json.Obj{Nil{}}:
      Unit
    case Json.Obj{(k, h) <> t}:
      Text(k, limit) & Valid(h, limit) & Valid(Json.Obj{t}, limit)

def blen(b: Bytes.Bytes) -> Nat:
  Bytes.Bytes{+len, buf} = b
  U32.to_nat(len)

# An upper bound on the compact text's length: six octets per string octet.
def size(v: Json.Val) -> Nat:
  match v:
    case Json.Null{}:
      4n
    case Json.Flag{on}:
      5n
    case Json.Num{s}:
      blen(s)
    case Json.Str{s}:
      2n+Nat.mul(blen(s), 6n)
    case Json.Arr{Nil{}}:
      2n
    case Json.Arr{h <> t}:
      1n+Nat.add(size(h), size(Json.Arr{t}))
    case Json.Obj{Nil{}}:
      2n
    case Json.Obj{(k, h) <> t}:
      1n+Nat.add(2n+Nat.mul(blen(k), 6n), 1n+Nat.add(size(h), size(Json.Obj{t})))

# Parsing undoes encoding for every valid value whose text fits a U32 length.
law roundtrip:
  for v: Json.Val
  for +limit: Nat
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  for ok: Valid(v, limit)
  for bound: MNat.lt(Nat.add(size(v), 3n), limit)
  {Json.parse.bytes(Json.encode.bytes(v)) == Some{v} : Maybe<&1, Json.Val>}

# The last matching field wins, regardless of earlier duplicate keys.
law get_last:
  for fields: List<&1, Bytes.Bytes & Json.Val>
  for key: String
  {Json.get(Json.Obj{fields}, key) == Lookup.last(fields, key) : Maybe<&1, Json.Val>}

def num(t: String) -> Json.Val:
  Json.Num{Json.utf8(t)}

def obj2(k: String, v: Json.Val, l: String, w: Json.Val) -> Json.Val:
  Json.Obj{Con{(Json.utf8(k), v), Con{(Json.utf8(l), w), Nil{}}}}

# encode.bytes as a byte string.
def eb(v: Json.Val) -> String:
  Bytes.to_string(Json.encode.bytes(v))
