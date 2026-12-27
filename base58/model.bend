# The reference conversion: one digit at a time, and a search of the alphabet for each character.
import Base
import ./base58.bend as B58

# Digit lists are little-endian: val(b, [d0, d1, d2]) = d0 + b * (d1 + b * d2).
def val(+b: Nat, ds: List<&2, Nat>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{+d, t}:
      Nat.add(d, Nat.mul(b, val(b, t)))

# Feeds the big-endian base-m digits xs into the base-b accumulator acc.
def convert(xs: List<&2, Nat>, +b: Nat, +m: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      acc
    case Con{+x, t}:
      convert(t, b, m, B58.mul_add(acc, b, m, x))

# Big-endian base-m digits to big-endian base-b digits. Each leading zero stays one leading zero.
def rebase(xs: List<&2, Nat>, +b: Nat, +m: Nat) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{0n, t}:
      Con{0n, rebase(t, b, m)}
    case Con{1n+p, t}:
      List.reverse(&2, Nat, B58.trim(convert(Con{1n+p, t}, b, m, Nil{})))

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

def code(c: Char) -> Nat:
  match c:
    case Chr{x}:
      U32.to_nat(x)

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

# The digit of each character, or None when one is outside the alphabet.
def digits(s: String) -> Maybe<&2, List<&2, Nat>>:
  match s:
    case SNil{}:
      Some{Nil{}}
    case SCon{+c, t}:
      B58.digits.cons(index(alphabet(), c), digits(t))

def decode.of(m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{ds}:
      Some{B58.chars(rebase(ds, 256n, 58n))}

def encode(+s: String) -> String:
  text(rebase(B58.octets(s), 58n, 256n))

def decode(+s: String) -> Maybe<&2, String>:
  decode.of(digits(s))
