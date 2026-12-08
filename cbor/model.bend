import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Octet lists and the Bytes they pack into.
def byte.text(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case c <> tail:
      SCon{Chr{c}, byte.text(tail)}

def pack(xs: List<&2, U32>) -> Bytes.Bytes:
  Bytes.from_string(byte.text(xs))

def octets(xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case +c <> tail:
      Sigma<&2, &2, {Bytes.b8(c) == c : U32}, h => octets(tail)>
