# Bech32 and Bech32m (BIP173, BIP350) for SegWit and Taproot addresses, with proven round trip and canonical decode. Source: https://github.com/paymog/bend-kit/tree/main/bech32
import Base

type Variant is Data:
  Bech32{}
  Bech32m{}

# A decoded string: the variant its checksum matches, the human-readable part, and the 5-bit data values.
type Parsed is Data:
  Parsed{variant: Variant, hrp: String, data: List<&2, Nat>}

def letter.of(d: U32) -> U32:
  match d:
    case 0:
      113
    case 1:
      112
    case 2:
      122
    case 3:
      114
    case 4:
      121
    case 5:
      57
    case 6:
      120
    case 7:
      56
    case 8:
      103
    case 9:
      102
    case 10:
      50
    case 11:
      116
    case 12:
      118
    case 13:
      100
    case 14:
      119
    case 15:
      48
    case 16:
      115
    case 17:
      51
    case 18:
      106
    case 19:
      110
    case 20:
      53
    case 21:
      52
    case 22:
      107
    case 23:
      104
    case 24:
      99
    case 25:
      101
    case 26:
      54
    case 27:
      109
    case 28:
      117
    case 29:
      97
    case 30:
      55
    case 31:
      108
    case _:
      0

def letter.if(ok: Bool, d: Nat) -> Char:
  match ok:
    case True{}:
      Chr{letter.of(U32.from_nat(d))}
    case False{}:
      Chr{0}

# Character d of the charset, or NUL past its end.
def letter(+d: Nat) -> Char:
  letter.if(Nat.is_lt(d, 32n), d)

def text(ds: List<&2, Nat>) -> String:
  match ds:
    case Nil{}:
      SNil{}
    case Con{+d, t}:
      SCon{letter(d), text(t)}

def digit.of(c: U32) -> Maybe<&2, Nat>:
  match c:
    case 113:
      Some{0n}
    case 112:
      Some{1n}
    case 122:
      Some{2n}
    case 114:
      Some{3n}
    case 121:
      Some{4n}
    case 57:
      Some{5n}
    case 120:
      Some{6n}
    case 56:
      Some{7n}
    case 103:
      Some{8n}
    case 102:
      Some{9n}
    case 50:
      Some{10n}
    case 116:
      Some{11n}
    case 118:
      Some{12n}
    case 100:
      Some{13n}
    case 119:
      Some{14n}
    case 48:
      Some{15n}
    case 115:
      Some{16n}
    case 51:
      Some{17n}
    case 106:
      Some{18n}
    case 110:
      Some{19n}
    case 53:
      Some{20n}
    case 52:
      Some{21n}
    case 107:
      Some{22n}
    case 104:
      Some{23n}
    case 99:
      Some{24n}
    case 101:
      Some{25n}
    case 54:
      Some{26n}
    case 109:
      Some{27n}
    case 117:
      Some{28n}
    case 97:
      Some{29n}
    case 55:
      Some{30n}
    case 108:
      Some{31n}
    case _:
      None{}

def digit.if(ascii: Bool, c: U32) -> Maybe<&2, Nat>:
  match ascii:
    case True{}:
      digit.of(c)
    case False{}:
      None{}

# The position of a character in the charset.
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

# The value of each character, or None when one is outside the charset.
def digits(s: String) -> Maybe<&2, List<&2, Nat>>:
  match s:
    case SNil{}:
      Some{Nil{}}
    case SCon{c, t}:
      digits.cons(digit(c), digits(t))

# The low five bits of v.
def five(v: Nat) -> U32:
  U32.from_nat(Nat.mod(v, 32n))

def xor(a: Nat, b: Nat) -> Nat:
  U32.to_nat(U32.xor(five(a), five(b)))

def xors(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs ys:
    case Con{+x, xt} Con{+y, yt}:
      Con{xor(x, y), xors(xt, yt)}
    case _ _:
      Nil{}

# The checksum state is six 5-bit symbols in the low 30 bits, the first symbol on top. The top two bits mean nothing.
def symbol(c: U32, k: Nat) -> Nat:
  U32.to_nat(U32.and(31, U32.shrn(c, k)))

def symbols(+c: U32) -> List<&2, Nat>:
  [symbol(c, 25n), symbol(c, 20n), symbol(c, 15n), symbol(c, 10n), symbol(c, 5n), symbol(c, 0n)]

def is_set(c: U32, k: Nat) -> Bool:
  U32.is_eq(U32.and(1, U32.shrn(c, k)), 1)

# g is a BIP173 generator row.
def mix(on: Bool, g: U32, +c: U32) -> U32:
  Bool.pick(U32, on, U32.xor(c, g), c)

def step(+c: U32, v: Nat) -> U32:
  mix(is_set(c, 29n), 705979059, mix(is_set(c, 28n), 1027748829, mix(is_set(c, 27n), 513874426, mix(is_set(c, 26n), 642813549, mix(is_set(c, 25n), 996825010,
    U32.xor(U32.shln(c, 5n), five(v)))))))

def polymod(xs: List<&2, Nat>, c: U32) -> U32:
  match xs:
    case Nil{}:
      c
    case Con{x, t}:
      polymod(t, step(c, x))

def code(c: Char) -> Nat:
  match c:
    case Chr{+x}:
      U32.to_nat(x)

def high(s: String) -> List<&2, Nat>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{+c, t}:
      Con{Nat.div(code(c), 32n), high(t)}

def low(s: String) -> List<&2, Nat>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{+c, t}:
      Con{Nat.mod(code(c), 32n), low(t)}

def constant(v: Variant) -> List<&2, Nat>:
  match v:
    case Bech32{}:
      [0n, 0n, 0n, 0n, 0n, 1n]
    case Bech32m{}:
      [21n, 28n, 16n, 12n, 5n, 3n]

# The checksum symbols for state c, which has every symbol before the checksum.
def checksum(v: Variant, c: U32) -> List<&2, Nat>:
  xors(symbols(polymod([0n, 0n, 0n, 0n, 0n, 0n], c)), constant(v))

def prefix(+hrp: String) -> U32:
  polymod(List.append(&2, Nat, high(hrp), Con{0n, low(hrp)}), 1)

def body(data: List<&2, Nat>, v: Variant, c: U32) -> String:
  match data:
    case Nil{}:
      text(checksum(v, c))
    case Con{+x, t}:
      SCon{letter(x), body(t, v, step(c, x))}

# The Bech32 or Bech32m string of hrp and 5-bit values (each below 32). hrp must be lowercase.
def encode(v: Variant, +hrp: String, data: List<&2, Nat>) -> String:
  hrp ++ SCon{'1', body(data, v, prefix(hrp))}

def len(s: String) -> Nat:
  match s:
    case SNil{}:
      0n
    case SCon{+c, t}:
      1n+len(t)

def is_upper(+c: Char) -> Bool:
  Bool.and(U32.is_le(65, Char.to_u32(c)), U32.is_le(Char.to_u32(c), 90))

def is_lower(+c: Char) -> Bool:
  Bool.and(U32.is_le(97, Char.to_u32(c)), U32.is_le(Char.to_u32(c), 122))

def any.upper(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{+c, t}:
      Bool.or(is_upper(c), any.upper(t))

def any.lower(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{+c, t}:
      Bool.or(is_lower(c), any.lower(t))

def lower.char(up: Bool, +c: Char) -> Char:
  match up:
    case True{}:
      Chr{(Char.to_u32(c) + 32 : U32)}
    case False{}:
      c

# s with ASCII 'A'..'Z' made lowercase.
def lower(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+c, t}:
      SCon{lower.char(is_upper(c), c), lower(t)}

# The part of a string after its last '1', and the part before it when there is one.
type Tail is Data:
  Whole{rest: String}
  Split{hrp: String, rest: String}

def cut.at(one: Bool, c: Char, rest: String) -> Tail:
  match one:
    case True{}:
      Split{SNil{}, rest}
    case False{}:
      Whole{SCon{c, rest}}

def cut.step(+c: Char, r: Tail) -> Tail:
  match r:
    case Whole{rest}:
      cut.at(Char.is_eq(c, '1'), c, rest)
    case Split{h, rest}:
      Split{SCon{c, h}, rest}

# Splits s at its last '1'.
def cut(s: String) -> Tail:
  match s:
    case SNil{}:
      Whole{SNil{}}
    case SCon{+c, t}:
      cut.step(c, cut(t))

def hrp.char(+c: Char) -> Bool:
  Bool.and(U32.is_le(33, Char.to_u32(c)), U32.is_le(Char.to_u32(c), 126))

def hrp.chars(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{+c, t}:
      Bool.and(hrp.char(c), hrp.chars(t))

# 1 to 83 characters, each from '!' to '~'.
def valid_hrp(+s: String) -> Bool:
  Bool.and(Bool.and(Nat.is_le(1n, len(s)), Nat.is_le(len(s), 83n)), hrp.chars(s))

def eqs(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{+x, xt} Con{+y, yt}:
      Bool.and(Nat.is_eq(x, y), eqs(xt, yt))
    case _ _:
      False{}

def match.variant(b: Bool, m: Bool, +hrp: String, +data: List<&2, Nat>) -> Maybe<&2, Parsed>:
  match b m:
    case True{} _:
      Some{Parsed{Bech32{}, hrp, data}}
    case False{} True{}:
      Some{Parsed{Bech32m{}, hrp, data}}
    case False{} False{}:
      None{}

def verify(+hrp: String, +data: List<&2, Nat>, chk: List<&2, Nat>, c: U32) -> Maybe<&2, Parsed>:
  +r = xors(chk, symbols(polymod([0n, 0n, 0n, 0n, 0n, 0n], c)))
  match.variant(eqs(r, constant(Bech32{})), eqs(r, constant(Bech32m{})), hrp, data)

# The first n values, the rest, and the state after the first n.
type Halves is Data:
  Halves{data: List<&2, Nat>, rest: List<&2, Nat>, c: U32}

def halves.cons(x: Nat, r: Halves) -> Halves:
  match r:
    case Halves{data, rest, c}:
      Halves{Con{x, data}, rest, c}

def halves(n: Nat, ds: List<&2, Nat>, c: U32) -> Halves:
  match n ds:
    case 0n ds:
      Halves{Nil{}, ds, c}
    case 1n+p Nil{}:
      Halves{Nil{}, Nil{}, c}
    case 1n+p Con{+x, t}:
      halves.cons(x, halves(p, t, step(c, x)))

def verify.halves(hrp: String, r: Halves) -> Maybe<&2, Parsed>:
  match r:
    case Halves{data, rest, c}:
      verify(hrp, data, rest, c)

def split6(ok: Bool, +hrp: String, ds: List<&2, Nat>, n: Nat) -> Maybe<&2, Parsed>:
  match ok:
    case False{}:
      None{}
    case True{}:
      verify.halves(hrp, halves(Nat.sub(n, 6n), ds, prefix(hrp)))

# The values and their count.
def sized.cons(x: Nat, r: List<&2, Nat> & Nat) -> List<&2, Nat> & Nat:
  (ds, n) = r
  (Con{x, ds}, 1n+n)

def sized(ds: List<&2, Nat>) -> List<&2, Nat> & Nat:
  match ds:
    case Nil{}:
      (Nil{}, 0n)
    case Con{x, t}:
      sized.cons(x, sized(t))

def parts.of(hrp: String, r: List<&2, Nat> & Nat) -> Maybe<&2, Parsed>:
  (ds, +n) = r
  split6(Nat.is_le(6n, n), hrp, ds, n)

def parts(hrp: String, m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Parsed>:
  match m:
    case None{}:
      None{}
    case Some{ds}:
      parts.of(hrp, sized(ds))

def checked(ok: Bool, hrp: String, rest: String) -> Maybe<&2, Parsed>:
  match ok:
    case False{}:
      None{}
    case True{}:
      parts(hrp, digits(rest))

def after.cut(r: Tail) -> Maybe<&2, Parsed>:
  match r:
    case Whole{rest}:
      None{}
    case Split{+h, rest}:
      checked(valid_hrp(h), h, rest)

# The lowercase of a string, whether it has an uppercase and a lowercase letter, and its length.
type Scan is Data:
  Scan{low: String, upper: Bool, lower: Bool, n: Nat}

def scan.step(+c: Char, +up: Bool, r: Scan) -> Scan:
  match r:
    case Scan{s, u, l, n}:
      Scan{SCon{lower.char(up, c), s}, Bool.or(up, u), Bool.or(is_lower(c), l), 1n+n}

def scan(s: String) -> Scan:
  match s:
    case SNil{}:
      Scan{SNil{}, False{}, False{}, 0n}
    case SCon{+c, t}:
      scan.step(c, is_upper(c), scan(t))

def after.scan(ok: Bool, s: String) -> Maybe<&2, Parsed>:
  match ok:
    case False{}:
      None{}
    case True{}:
      after.cut(cut(s))

def decode.scan(r: Scan) -> Maybe<&2, Parsed>:
  match r:
    case Scan{s, u, l, n}:
      after.scan(Bool.and(Nat.is_le(n, 90n), Bool.not(Bool.and(u, l))), s)

# The variant, hrp, and data of a Bech32 or Bech32m string of at most 90 characters, all lowercase or all uppercase.
def decode(s: String) -> Maybe<&2, Parsed>:
  decode.scan(scan(s))
