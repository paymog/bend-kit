# Generated from json/LAWS.bend by python3 scripts/gen-hub-proof.py.
import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../value-model.bend as Model
import ./value-model.bend as Model2
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./number-proof.bend as Num
import bend-kit-json@0.7.3.3/json.bend as Json

def Text(b: Bytes.Bytes, +limit: Nat) -> Type:
  &xs: List<&2, U32> -> {Model.pack(xs) == b : Bytes.Bytes} & Model2.Text.valid(xs) & MNat.lt(Nat.add(List.length(&2, U32, xs), 3n), limit)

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
