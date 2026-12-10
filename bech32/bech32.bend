# Bech32 and Bech32m (BIP173, BIP350) for SegWit and Taproot addresses, with proven round trip and canonical decode. Source: https://github.com/paymog/bend-kit/tree/main/bech32
import Base

type Variant is Data:
  Bech32{}
  Bech32m{}

# A decoded string: the variant its checksum matches, the human-readable part, and the 5-bit data values.
type Parsed is Data:
  Parsed{variant: Variant, hrp: String, data: List<&2, Nat>}

# Where the last '1' splits a string.
type Cut is Data:
  Cut{hrp: String, rest: String}

def charset() -> String:
  "qpzry9x8gf2tvdw0s3jn54khce6mua7l"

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
      SCon{at(charset(), d), text(t)}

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
    case SCon{+c, t}:
      digits.cons(index(charset(), c), digits(t))

# The low k bits of a XOR b.
def xor.go(k: Nat, +a: Nat, +b: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+j:
      Nat.add(Nat.mod(Nat.add(Nat.mod(a, 2n), Nat.mod(b, 2n)), 2n), Nat.mul(2n, xor.go(j, Nat.div(a, 2n), Nat.div(b, 2n))))

def xor(+a: Nat, +b: Nat) -> Nat:
  Nat.mod(xor.go(5n, a, b), 32n)

def xors(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs ys:
    case Con{+x, xt} Con{+y, yt}:
      Con{xor(x, y), xors(xt, yt)}
    case _ _:
      Nil{}

# The checksum state is six 5-bit symbols, the top symbol first; these are the BIP173 generator rows.
def gen(i: Nat) -> List<&2, Nat>:
  match i:
    case 0n:
      [29n, 22n, 20n, 21n, 29n, 18n]
    case 1n:
      [19n, 5n, 1n, 3n, 19n, 13n]
    case 2n:
      [15n, 10n, 2n, 6n, 15n, 26n]
    case 3n:
      [30n, 20n, 4n, 12n, 30n, 29n]
    case _:
      [21n, 1n, 8n, 24n, 21n, 19n]

def mix(bit: Nat, +i: Nat, st: List<&2, Nat>) -> List<&2, Nat>:
  match bit:
    case 0n:
      st
    case _:
      xors(st, gen(i))

# Folds generator rows 0..4 into st, one for each set bit of b.
def mix.all(+b: Nat, st: List<&2, Nat>) -> List<&2, Nat>:
  +b1 = Nat.div(b, 2n)
  +b2 = Nat.div(b1, 2n)
  +b3 = Nat.div(b2, 2n)
  +b4 = Nat.div(b3, 2n)
  mix(Nat.mod(b4, 2n), 4n, mix(Nat.mod(b3, 2n), 3n, mix(Nat.mod(b2, 2n), 2n, mix(Nat.mod(b1, 2n), 1n, mix(Nat.mod(b, 2n), 0n, st)))))

def step(st: List<&2, Nat>, +v: Nat) -> List<&2, Nat>:
  match st:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      mix.all(b, List.append(&2, Nat, rest, [Nat.mod(v, 32n)]))

def polymod(xs: List<&2, Nat>, st: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      st
    case Con{+x, t}:
      polymod(t, step(st, x))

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

def state(+hrp: String, +data: List<&2, Nat>) -> List<&2, Nat>:
  +pre = List.append(&2, Nat, high(hrp), Con{0n, low(hrp)})
  polymod(List.append(&2, Nat, pre, List.append(&2, Nat, data, [0n, 0n, 0n, 0n, 0n, 0n])), [0n, 0n, 0n, 0n, 0n, 1n])

def constant(v: Variant) -> List<&2, Nat>:
  match v:
    case Bech32{}:
      [0n, 0n, 0n, 0n, 0n, 1n]
    case Bech32m{}:
      [21n, 28n, 16n, 12n, 5n, 3n]

def checksum(+v: Variant, +hrp: String, +data: List<&2, Nat>) -> List<&2, Nat>:
  xors(state(hrp, data), constant(v))

# The Bech32 or Bech32m string of hrp and 5-bit values (each below 32). hrp must be lowercase.
def encode(+v: Variant, +hrp: String, +data: List<&2, Nat>) -> String:
  hrp ++ SCon{'1', text(List.append(&2, Nat, data, checksum(v, hrp, data)))}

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

def cut.step(+c: Char, +t: String, r: Maybe<&2, Cut>) -> Maybe<&2, Cut>:
  match r:
    case Some{Cut{+h, +d}}:
      Some{Cut{SCon{c, h}, d}}
    case None{}:
      Bool.pick(Maybe<&2, Cut>, Char.is_eq(c, '1'), Some{Cut{SNil{}, t}}, None{})

# Splits s at its last '1'.
def cut(s: String) -> Maybe<&2, Cut>:
  match s:
    case SNil{}:
      None{}
    case SCon{+c, +t}:
      cut.step(c, t, cut(t))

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

# The checksum must equal checksum(v, hrp, data) for one variant v.
def verify(+hrp: String, +data: List<&2, Nat>, +chk: List<&2, Nat>) -> Maybe<&2, Parsed>:
  +r = xors(chk, state(hrp, data))
  match.variant(eqs(r, constant(Bech32{})), eqs(r, constant(Bech32m{})), hrp, data)

def split6(ok: Bool, +hrp: String, +ds: List<&2, Nat>) -> Maybe<&2, Parsed>:
  match ok:
    case False{}:
      None{}
    case True{}:
      +n = Nat.sub(List.length(&2, Nat, ds), 6n)
      verify(hrp, List.take(&2, Nat, ds, n), List.drop(&2, Nat, ds, n))

def parts(+hrp: String, m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Parsed>:
  match m:
    case None{}:
      None{}
    case Some{+ds}:
      split6(Nat.is_le(6n, List.length(&2, Nat, ds)), hrp, ds)

def checked(ok: Bool, +hrp: String, +rest: String) -> Maybe<&2, Parsed>:
  match ok:
    case False{}:
      None{}
    case True{}:
      parts(hrp, digits(rest))

def after.cut(m: Maybe<&2, Cut>) -> Maybe<&2, Parsed>:
  match m:
    case None{}:
      None{}
    case Some{Cut{+h, +r}}:
      checked(valid_hrp(h), h, r)

def after.case(mixed: Bool, +s: String) -> Maybe<&2, Parsed>:
  match mixed:
    case True{}:
      None{}
    case False{}:
      after.cut(cut(lower(s)))

def after.len(ok: Bool, +s: String) -> Maybe<&2, Parsed>:
  match ok:
    case False{}:
      None{}
    case True{}:
      after.case(Bool.and(any.upper(s), any.lower(s)), s)

# The variant, hrp, and data of a Bech32 or Bech32m string of at most 90 characters, all lowercase or all uppercase.
def decode(+s: String) -> Maybe<&2, Parsed>:
  after.len(Nat.is_le(len(s), 90n), s)
