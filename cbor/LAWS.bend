import Base
import ./cbor.bend as Cbor
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./model.bend as Model
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def utf8(r: Bytes.Bytes & Bool) -> Bool:
  (_, ok) = r
  ok

def simple(v: Cbor.Simple) -> Bool:
  match v:
    case Cbor.Other{+value}:
      U32.is_lt(value, 20) || (U32.is_le(32, value) && U32.is_le(value, 255))
    case _:
      True{}

def float(v: Cbor.Float) -> Bool:
  match v:
    case Cbor.Half{bits}:
      U32.is_eq(U32.shrn(bits, 16n), 0)
    case _:
      True{}

def valid(v: Cbor.Val) -> Bool:
  match v:
    case Cbor.Arr{items}:
      match items:
        case Nil{}:
          True{}
        case Con{h, t}:
          valid(h) && valid(Cbor.Arr{t})
    case Cbor.Obj{items}:
      match items:
        case Nil{}:
          True{}
        case Con{(k, x), t}:
          (valid(k) && valid(x)) && valid(Cbor.Obj{t})
    case Cbor.Tag{number, value}:
      valid(value)
    case Cbor.TStr{value}:
      utf8(Cbor.text.check(value))
    case Cbor.Flt{value}:
      float(value)
    case Cbor.Sim{value}:
      simple(value)
    case _:
      True{}

# Encode succeeds exactly when every nested value satisfies the scalar rules.
law encode_totality:
  for v: Cbor.Val
  {Maybe.is_some(&1, Bytes.Bytes, Cbor.encode(v)) == valid(v) : Bool}

def redec(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&1, Cbor.Val>:
  match m:
    case Some{b}:
      Cbor.decode(b)
    case None{}:
      None{}

def rt(v: Cbor.Val) -> Maybe<&1, Cbor.Val>:
  redec(Cbor.encode(v))

def t(s: String) -> Cbor.Val:
  Cbor.TStr{Bytes.from_string(s)}

# Values that encode and decode back
# ----------------------------------
# A byte or text string holds the packed octets of fewer than limit - 3 bytes,
# and text is UTF-8. Every nested value passes the encoder's scalar rules.

def Payload(b: Bytes.Bytes, +limit: Nat) -> Type:
  &xs: List<&2, U32> -> {Model.pack(xs) == b : Bytes.Bytes} & Model.octets(xs) & MNat.lt(Nat.add(List.length(&2, U32, xs), 3n), limit)

def Text(b: Bytes.Bytes, +limit: Nat) -> Type:
  &xs: List<&2, U32> -> {Model.pack(xs) == b : Bytes.Bytes} & Model.octets(xs) & {utf8(Cbor.text.check(Model.pack(xs))) == True{} : Bool} & MNat.lt(Nat.add(List.length(&2, U32, xs), 3n), limit)

def Valid(v: Cbor.Val, +limit: Nat) -> Type:
  match v:
    case Cbor.BStr{b}:
      Payload(b, limit)
    case Cbor.TStr{b}:
      Text(b, limit)
    case Cbor.Arr{Nil{}}:
      Unit
    case Cbor.Arr{h <> t}:
      Valid(h, limit) & Valid(Cbor.Arr{t}, limit)
    case Cbor.Obj{Nil{}}:
      Unit
    case Cbor.Obj{(k, x) <> t}:
      Valid(k, limit) & Valid(x, limit) & Valid(Cbor.Obj{t}, limit)
    case Cbor.Tag{n, x}:
      Valid(x, limit)
    case Cbor.Sim{s}:
      {simple(s) == True{} : Bool}
    case Cbor.Flt{f}:
      {float(f) == True{} : Bool}
    case _:
      Unit

def blen(b: Bytes.Bytes) -> Nat:
  Bytes.Bytes{+len, buf} = b
  U32.to_nat(len)

# An upper bound on the encoding's length: 9 octets per head, 5 per string or container head.
def size(v: Cbor.Val) -> Nat:
  match v:
    case Cbor.BStr{b}:
      5n+blen(b)
    case Cbor.TStr{b}:
      5n+blen(b)
    case Cbor.Arr{Nil{}}:
      5n
    case Cbor.Arr{h <> t}:
      5n+Nat.add(size(h), size(Cbor.Arr{t}))
    case Cbor.Obj{Nil{}}:
      5n
    case Cbor.Obj{(k, x) <> t}:
      5n+Nat.add(Nat.add(size(k), size(x)), size(Cbor.Obj{t}))
    case Cbor.Tag{n, x}:
      9n+size(x)
    case _:
      9n

# Decoding undoes encoding for every valid value whose encoding fits a U32 length.
law roundtrip:
  for v: Cbor.Val
  for +limit: Nat
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  for ok: Valid(v, limit)
  for bound: MNat.lt(Nat.add(size(v), 3n), limit)
  {rt(v) == Some{v} : Maybe<&1, Cbor.Val>}
