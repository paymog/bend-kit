import Base
import ./huffman.bend as Huff

import bend-mathlib@0.8.0.0/nat.bend as MNat

def step(code: Huff.Code, rev: String) -> Maybe<&2, Huff.Decoder>:
  Huff.Code{bits, width} = code
  Huff.decode.step(U32.to_nat(width), bits, Huff.Decoder{0, 0, rev})

def One(+c: U32, rev: String) -> Type:
  {step(Huff.code(c), rev) == Some{Huff.Decoder{0, 0, SCon{Chr{c}, rev}}} : Maybe<&2, Huff.Decoder>}

# A finite certificate for all RFC 7541 codes. Each leaf runs the shipped
# streaming decoder, including prefix recognition, with arbitrary output.
def Table(n: Nat, +base: Nat, +rev: String) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      One(U32.from_nat(base), rev) & Table(p, 1n+base, rev)

def select(n: Nat, off: Nat, +base: Nat, +rev: String, h: MNat.lt(off, n), cert: Table(n, base, rev)) ->
    One(U32.from_nat(Nat.add(base, off)), rev):
  match n off:
    case 0n _:
      Empty.absurd(One(U32.from_nat(Nat.add(base, off)), rev), MNat.lt_zero(off)(h))
    case 1n+p 0n:
      (head, _) = cert
      %Equal.sym(Nat, Nat.add(base, 0n), base, MNat.add_zero(base)) : One(U32.from_nat(_), rev)
      head
    case 1n+p 1n+q:
      (_, tail) = cert
      %Equal.sym(Nat, Nat.add(base, 1n+q), 1n+Nat.add(base, q), MNat.add_succ(base, q)) : One(U32.from_nat(_), rev)
      select(p, q, 1n+base, rev, h, tail)
