import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./bech32.bend as B32

# Every value fits in 5 bits.
def Fives(xs: List<&2, Nat>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, t}:
      MNat.lt(x, 32n) & Fives(t)

# Every valid lowercase hrp and 5-bit data that fit in 90 characters decode back from their string, with the same variant.
law roundtrip:
  for +v: B32.Variant
  for +hrp: String
  for +data: List<&2, Nat>
  for valid: {B32.valid_hrp(hrp) == True{} : Bool}
  for lower: {B32.any.upper(hrp) == False{} : Bool}
  for fives: Fives(data)
  for fit: MNat.le(Nat.add(Nat.add(B32.len(hrp), List.length(&2, Nat, data)), 7n), 90n)
  {B32.decode(B32.encode(v, hrp, data)) == Some{B32.Parsed{v, hrp, data}} : Maybe<&2, B32.Parsed>}

# Decode accepts only the strings encode makes, in either case: whatever it decodes encodes back to the lowercase string.
law canonical:
  for +s: String
  for +v: B32.Variant
  for +hrp: String
  for +data: List<&2, Nat>
  for h: {B32.decode(s) == Some{B32.Parsed{v, hrp, data}} : Maybe<&2, B32.Parsed>}
  {B32.encode(v, hrp, data) == B32.lower(s) : String}
