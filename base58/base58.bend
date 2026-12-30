# Base58 with the Bitcoin alphabet, for addresses, WIF keys, and extended keys, with proven round trips. Source: https://github.com/paymog/bend-kit/tree/main/base58
import Base
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes

# The base-b digits of c. f only bounds the recursion; c <= f is enough when b >= 2.
def spill(f: Nat, +b: Nat, +c: Nat) -> List<&2, Nat>:
  match f c:
    case 0n _:
      Nil{}
    case 1n+g 0n:
      Nil{}
    case 1n+g 1n+p:
      Con{Nat.mod(1n+p, b), spill(g, b, Nat.div(1n+p, b))}

# The base-b digits of ds * m + c. Digit lists are little-endian.
def mul_add(ds: List<&2, Nat>, +b: Nat, +m: Nat, +c: Nat) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      spill(c, b, c)
    case Con{+d, t}:
      +x = Nat.add(Nat.mul(d, m), c)
      Con{Nat.mod(x, b), mul_add(t, b, m, Nat.div(x, b))}

# Feeds the big-endian base-m digits xs into the base-big accumulator acc, 1n+j digits at a time.
# g is the value of the digits since the last feed, and p is m to their count.
def gather(xs: List<&2, Nat>, left: Nat, +j: Nat, +m: Nat, +big: Nat, +g: Nat, +p: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match xs left:
    case Nil{} _:
      mul_add(acc, big, p, g)
    case Con{+x, t} 0n:
      gather(t, j, j, m, big, x, m, mul_add(acc, big, p, g))
    case Con{+x, t} 1n+r:
      gather(t, r, j, m, big, Nat.add(Nat.mul(g, m), x), Nat.mul(p, m), acc)

# The low k base-b digits of d, then rest.
def low(k: Nat, +d: Nat, +b: Nat, rest: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case 0n:
      rest
    case 1n+q:
      Con{Nat.mod(d, b), low(q, Nat.div(d, b), b, rest)}

def expand(ds: List<&2, Nat>, +k: Nat, +b: Nat) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, t}:
      low(k, d, b, expand(t, k, b))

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
# It works on limbs of 1n+k digits. Nat holds 48 bits, so b^(1n+k) * m^(1n+j) must fit them.
def rebase(xs: List<&2, Nat>, +b: Nat, +k: Nat, +m: Nat, +j: Nat) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{0n, t}:
      Con{0n, rebase(t, b, k, m, j)}
    case Con{1n+p, t}:
      List.reverse(&2, Nat, trim(expand(gather(Con{1n+p, t}, 1n+j, j, m, Nat.pow(b, 1n+k), 0n, 1n, Nil{}), 1n+k, b)))

# Four base-58 digits and three octets each fit 24 bits.
def to_58(xs: List<&2, Nat>) -> List<&2, Nat>:
  rebase(xs, 58n, 3n, 256n, 2n)

def to_256(ds: List<&2, Nat>) -> List<&2, Nat>:
  rebase(ds, 256n, 2n, 58n, 3n)

def letter.of(d: U32) -> U32:
  match d:
    case 0:
      49
    case 1:
      50
    case 2:
      51
    case 3:
      52
    case 4:
      53
    case 5:
      54
    case 6:
      55
    case 7:
      56
    case 8:
      57
    case 9:
      65
    case 10:
      66
    case 11:
      67
    case 12:
      68
    case 13:
      69
    case 14:
      70
    case 15:
      71
    case 16:
      72
    case 17:
      74
    case 18:
      75
    case 19:
      76
    case 20:
      77
    case 21:
      78
    case 22:
      80
    case 23:
      81
    case 24:
      82
    case 25:
      83
    case 26:
      84
    case 27:
      85
    case 28:
      86
    case 29:
      87
    case 30:
      88
    case 31:
      89
    case 32:
      90
    case 33:
      97
    case 34:
      98
    case 35:
      99
    case 36:
      100
    case 37:
      101
    case 38:
      102
    case 39:
      103
    case 40:
      104
    case 41:
      105
    case 42:
      106
    case 43:
      107
    case 44:
      109
    case 45:
      110
    case 46:
      111
    case 47:
      112
    case 48:
      113
    case 49:
      114
    case 50:
      115
    case 51:
      116
    case 52:
      117
    case 53:
      118
    case 54:
      119
    case 55:
      120
    case 56:
      121
    case 57:
      122
    case _:
      0

def letter.if(ok: Bool, d: Nat) -> Char:
  match ok:
    case True{}:
      Chr{letter.of(U32.from_nat(d))}
    case False{}:
      Chr{0}

# Character d of the alphabet, or NUL past its end.
def letter(+d: Nat) -> Char:
  letter.if(Nat.is_lt(d, 58n), d)

def text(ds: List<&2, Nat>) -> String:
  match ds:
    case Nil{}:
      SNil{}
    case Con{+d, t}:
      SCon{letter(d), text(t)}

def digit.of(c: U32) -> Maybe<&2, Nat>:
  match c:
    case 49:
      Some{0n}
    case 50:
      Some{1n}
    case 51:
      Some{2n}
    case 52:
      Some{3n}
    case 53:
      Some{4n}
    case 54:
      Some{5n}
    case 55:
      Some{6n}
    case 56:
      Some{7n}
    case 57:
      Some{8n}
    case 65:
      Some{9n}
    case 66:
      Some{10n}
    case 67:
      Some{11n}
    case 68:
      Some{12n}
    case 69:
      Some{13n}
    case 70:
      Some{14n}
    case 71:
      Some{15n}
    case 72:
      Some{16n}
    case 74:
      Some{17n}
    case 75:
      Some{18n}
    case 76:
      Some{19n}
    case 77:
      Some{20n}
    case 78:
      Some{21n}
    case 80:
      Some{22n}
    case 81:
      Some{23n}
    case 82:
      Some{24n}
    case 83:
      Some{25n}
    case 84:
      Some{26n}
    case 85:
      Some{27n}
    case 86:
      Some{28n}
    case 87:
      Some{29n}
    case 88:
      Some{30n}
    case 89:
      Some{31n}
    case 90:
      Some{32n}
    case 97:
      Some{33n}
    case 98:
      Some{34n}
    case 99:
      Some{35n}
    case 100:
      Some{36n}
    case 101:
      Some{37n}
    case 102:
      Some{38n}
    case 103:
      Some{39n}
    case 104:
      Some{40n}
    case 105:
      Some{41n}
    case 106:
      Some{42n}
    case 107:
      Some{43n}
    case 109:
      Some{44n}
    case 110:
      Some{45n}
    case 111:
      Some{46n}
    case 112:
      Some{47n}
    case 113:
      Some{48n}
    case 114:
      Some{49n}
    case 115:
      Some{50n}
    case 116:
      Some{51n}
    case 117:
      Some{52n}
    case 118:
      Some{53n}
    case 119:
      Some{54n}
    case 120:
      Some{55n}
    case 121:
      Some{56n}
    case 122:
      Some{57n}
    case _:
      None{}

def digit.if(ascii: Bool, c: U32) -> Maybe<&2, Nat>:
  match ascii:
    case True{}:
      digit.of(c)
    case False{}:
      None{}

# The position of a character in the alphabet.
def digit(c: Char) -> Maybe<&2, Nat>:
  match c:
    case Chr{+x}:
      digit.if(U32.is_lt(x, 128), x)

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
    case SCon{c, t}:
      digits.cons(digit(c), digits(t))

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
      Some{chars(to_256(ds))}

# Base58 of an octet string: one character per code, each below 256. Each leading NUL becomes a leading '1'.
def encode(+s: String) -> String:
  text(to_58(octets(s)))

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
