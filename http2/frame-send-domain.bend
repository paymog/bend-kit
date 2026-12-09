import Base
import ./http2.bend as H
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./frame-bytes-proof.bend as Wire
import bend-mathlib@0.8.0.0/nat.bend as MNat

def after(+max: U32, r: Result<&1, &1, H.Error, Bytes.Bytes>, rest: Bytes.Bytes) -> H.Decode:
  match r:
    case Fail{e}:
      H.Bad{e}
    case Done{b}:
      H.parse(max, Bytes.append(b, rest))

def FrameFits(+len: U32, +rest: U32, +lim: Nat) -> Data:
  MNat.lt(Nat.add(Nat.add(Nat.add(U32.to_nat(len), 9n), U32.to_nat(rest)), 3n), lim)

def payload(f: H.Frame) -> Bytes.Bytes:
  H.Frame{_, _, _, b} = f
  b

def SendValid(+max: U32, f: H.Frame) -> Type:
  H.Frame{kind, flags, id, b} = f
  {U32.is_gt(Wire.size(b), max) == False{} : Bool} &
  {U32.is_gt(Wire.size(b), 16777215) == False{} : Bool} &
  {U32.is_gt(kind, 255) == False{} : Bool} &
  {U32.is_gt(flags, 255) == False{} : Bool} &
  {U32.and(id, 2147483647) == id : U32} &
  {H.inspect(max, kind, flags, id, b) == H.Valid{H.Frame{kind, flags, id, b}} : H.Checked} &
  {U32.is_eq(U32.and(flags, U32.not(H.allowed(kind))), 0) == True{} : Bool}
