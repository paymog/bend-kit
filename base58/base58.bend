# Base58 with the Bitcoin alphabet, for addresses, WIF keys, and extended keys, with proven round trips. Source: https://github.com/paymog/bend-kit/tree/main/base58
import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

# Digit lists are little-endian: val(b, [d0, d1, d2]) = d0 + b * (d1 + b * d2).
def val(+b: Nat, ds: List<&2, Nat>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{+d, t}:
      Nat.add(d, Nat.mul(b, val(b, t)))

# The base-b digits of c. f only bounds the recursion; c <= f is enough when b >= 2.
def spill(f: Nat, +b: Nat, +c: Nat) -> List<&2, Nat>:
  match f c:
    case 0n _:
      Nil{}
    case 1n+g 0n:
      Nil{}
    case 1n+g 1n+p:
      Con{Nat.mod(1n+p, b), spill(g, b, Nat.div(1n+p, b))}

# The digits of val(b, ds) * m + c.
def mul_add(ds: List<&2, Nat>, +b: Nat, +m: Nat, +c: Nat) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      spill(c, b, c)
    case Con{+d, t}:
      +x = Nat.add(Nat.mul(d, m), c)
      Con{Nat.mod(x, b), mul_add(t, b, m, Nat.div(x, b))}

# Feeds the big-endian base-m digits xs into the base-b accumulator acc.
def convert(xs: List<&2, Nat>, +b: Nat, +m: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      acc
    case Con{+x, t}:
      convert(t, b, m, mul_add(acc, b, m, x))

def trim.cons(t: List<&2, Nat>, +d: Nat) -> List<&2, Nat>:
  match t d:
    case Nil{} 0n:
      Nil{}
    case Nil{} 1n+p:
      [1n+p]
    case Con{h, r} _:
      Con{d, Con{h, r}}

# Drops the high zero digits.
def trim(ds: List<&2, Nat>) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, t}:
      trim.cons(trim(t), d)

# Big-endian base-m digits to big-endian base-b digits. Each leading zero stays one leading zero.
def rebase(xs: List<&2, Nat>, +b: Nat, +m: Nat) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{0n, t}:
      Con{0n, rebase(t, b, m)}
    case Con{1n+p, t}:
      List.reverse(&2, Nat, trim(convert(Con{1n+p, t}, b, m, Nil{})))

def alphabet() -> String:
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

# Character d of s, or NUL past its end.
def at(s: String, d: Nat) -> Char:
  match s d:
    case SNil{} _:
      Chr{0}
    case SCon{c, t} 0n:
      c
    case SCon{c, t} 1n+e:
      at(t, e)

def index.step(hit: Bool, rest: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit rest:
    case True{} _:
      Some{0n}
    case False{} None{}:
      None{}
    case False{} Some{+i}:
      Some{1n+i}

# The first position of c in s.
def index(s: String, +c: Char) -> Maybe<&2, Nat>:
  match s:
    case SNil{}:
      None{}
    case SCon{+h, t}:
      index.step(Char.is_eq(h, c), index(t, c))

def text(ds: List<&2, Nat>) -> String:
  match ds:
    case Nil{}:
      SNil{}
    case Con{+d, t}:
      SCon{at(alphabet(), d), text(t)}

def digits.cons(d: Maybe<&2, Nat>, rest: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match d rest:
    case Some{+x} Some{t}:
      Some{Con{x, t}}
    case _ _:
      None{}

# The digit of each character, or None when one is outside the alphabet.
def digits(s: String) -> Maybe<&2, List<&2, Nat>>:
  match s:
    case SNil{}:
      Some{Nil{}}
    case SCon{+c, t}:
      digits.cons(index(alphabet(), c), digits(t))

def octets(s: String) -> List<&2, Nat>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{+c}, t}:
      Con{U32.to_nat(c), octets(t)}

def chars(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{+x, t}:
      SCon{Chr{U32.from_nat(x)}, chars(t)}

def chars.of(m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{xs}:
      Some{chars(xs)}

def decode.of(m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{ds}:
      Some{chars(rebase(ds, 256n, 58n))}

# Base58 of an octet string: one character per code, each below 256. Each leading NUL becomes a leading '1'.
def encode(+s: String) -> String:
  text(rebase(octets(s), 58n, 256n))

# The octet string of Base58 text, or None when a character is outside the alphabet.
def decode(+s: String) -> Maybe<&2, String>:
  decode.of(digits(s))

def encode.bytes(b: Bytes.Bytes) -> String:
  encode(Bytes.to_string(b))

def decode.bytes.of(m: Maybe<&2, String>) -> Maybe<&1, Bytes.Bytes>:
  match m:
    case None{}:
      None{}
    case Some{+s}:
      Some{Bytes.from_string(s)}

def decode.bytes(+s: String) -> Maybe<&1, Bytes.Bytes>:
  decode.bytes.of(decode(s))
