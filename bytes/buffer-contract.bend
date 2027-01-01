import Base
import ./bytes.bend as Bytes

def right(r: Bytes.Bytes & Bytes.Bytes) -> String:
  Bytes.to_string(Bytes.snd(r))

def blen(b: Bytes.Bytes) -> Nat:
  Bytes.Bytes{+len, buf} = b
  U32.to_nat(len)

# The byte count, byte string, and canonical flag of each piece of a list.
def total(xs: List<&1, Bytes.Bytes>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, t}:
      Nat.add(blen(x), total(t))

def cat(xs: List<&1, Bytes.Bytes>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{x, t}:
      Bytes.to_string(x) ++ cat(t)

def all_canonical(xs: List<&1, Bytes.Bytes>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{x, t}:
      {Bytes.canonical(x) == True{} : Bool} & all_canonical(t)
