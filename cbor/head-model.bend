import Base
import ./cbor.bend as Cbor
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# The octets the encoder writes for heads, before the writer keeps their low 8 bits.
def lead(+major: U32, +ai: U32) -> U32:
  U32.or(U32.shln(major, 5n), ai)

def raw4(+v: U32) -> List<&2, U32>:
  [U32.shrn(v, 24n), U32.shrn(v, 16n), U32.shrn(v, 8n), v]

def hraw.sixteen(fits: Bool, +major: U32, +v: U32) -> List<&2, U32>:
  match fits:
    case True{}:
      [lead(major, 25), U32.shrn(v, 8n), v]
    case False{}:
      lead(major, 26) <> raw4(v)

def hraw.eight(fits: Bool, +major: U32, +v: U32) -> List<&2, U32>:
  match fits:
    case True{}:
      [lead(major, 24), v]
    case False{}:
      hraw.sixteen(U32.is_eq(U32.shrn(v, 16n), 0), major, v)

def hraw.small(small: Bool, +major: U32, +v: U32) -> List<&2, U32>:
  match small:
    case True{}:
      [lead(major, v)]
    case False{}:
      hraw.eight(U32.is_le(v, 255), major, v)

def hraw(+major: U32, +v: U32) -> List<&2, U32>:
  hraw.small(U32.is_lt(v, 24), major, v)

def uraw.small(small: Bool, +major: U32, +hi: U32, +lo: U32) -> List<&2, U32>:
  match small:
    case True{}:
      hraw(major, lo)
    case False{}:
      lead(major, 27) <> List.append(&2, U32, raw4(hi), raw4(lo))

def uraw(+major: U32, v: Cbor.W64) -> List<&2, U32>:
  match v:
    case Cbor.W64{+hi, +lo}:
      uraw.small(U32.is_eq(hi, 0), major, hi, lo)

def sraw(s: Cbor.Simple) -> List<&2, U32>:
  match s:
    case Cbor.SFalse{}:
      [244]
    case Cbor.STrue{}:
      [245]
    case Cbor.SNull{}:
      [246]
    case Cbor.SUndefined{}:
      [247]
    case Cbor.Other{+v}:
      hraw(7, v)

def fraw(f: Cbor.Float) -> List<&2, U32>:
  match f:
    case Cbor.Half{+b}:
      [249, U32.shrn(b, 8n), b]
    case Cbor.Single{+b}:
      250 <> raw4(b)
    case Cbor.Double{Cbor.W64{+hi, +lo}}:
      251 <> List.append(&2, U32, raw4(hi), raw4(lo))

# The low 8 bits of each.
def bm(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case +c <> t:
      Bytes.b8(c) <> bm(t)

# The additional info of each head.
def hai.sixteen(fits: Bool) -> U32:
  match fits:
    case True{}:
      25
    case False{}:
      26

def hai.eight(fits: Bool, +v: U32) -> U32:
  match fits:
    case True{}:
      24
    case False{}:
      hai.sixteen(U32.is_eq(U32.shrn(v, 16n), 0))

def hai.small(small: Bool, +v: U32) -> U32:
  match small:
    case True{}:
      v
    case False{}:
      hai.eight(U32.is_le(v, 255), v)

def hai(+v: U32) -> U32:
  hai.small(U32.is_lt(v, 24), v)

def uai.small(small: Bool, +lo: U32) -> U32:
  match small:
    case True{}:
      hai(lo)
    case False{}:
      27

def uai(v: Cbor.W64) -> U32:
  match v:
    case Cbor.W64{+hi, +lo}:
      uai.small(U32.is_eq(hi, 0), lo)
