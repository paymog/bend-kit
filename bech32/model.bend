# The reference codec: Nat checksum symbols, and a search of the charset for each character.
import Base
import ./bech32.bend as B32

type Cut is Data:
  Cut{hrp: String, rest: String}

def charset() -> String:
  "qpzry9x8gf2tvdw0s3jn54khce6mua7l"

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

def digits(s: String) -> Maybe<&2, List<&2, Nat>>:
  match s:
    case SNil{}:
      Some{Nil{}}
    case SCon{+c, t}:
      B32.digits.cons(index(charset(), c), digits(t))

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

def state(+hrp: String, +data: List<&2, Nat>) -> List<&2, Nat>:
  +pre = List.append(&2, Nat, B32.high(hrp), Con{0n, B32.low(hrp)})
  polymod(List.append(&2, Nat, pre, List.append(&2, Nat, data, [0n, 0n, 0n, 0n, 0n, 0n])), [0n, 0n, 0n, 0n, 0n, 1n])

def checksum(+v: B32.Variant, +hrp: String, +data: List<&2, Nat>) -> List<&2, Nat>:
  xors(state(hrp, data), B32.constant(v))

def encode(+v: B32.Variant, +hrp: String, +data: List<&2, Nat>) -> String:
  hrp ++ SCon{'1', text(List.append(&2, Nat, data, checksum(v, hrp, data)))}

def cut.step(+c: Char, +t: String, r: Maybe<&2, Cut>) -> Maybe<&2, Cut>:
  match r:
    case Some{Cut{+h, +d}}:
      Some{Cut{SCon{c, h}, d}}
    case None{}:
      Bool.pick(Maybe<&2, Cut>, Char.is_eq(c, '1'), Some{Cut{SNil{}, t}}, None{})

def cut(s: String) -> Maybe<&2, Cut>:
  match s:
    case SNil{}:
      None{}
    case SCon{+c, +t}:
      cut.step(c, t, cut(t))

def verify(+hrp: String, +data: List<&2, Nat>, +chk: List<&2, Nat>) -> Maybe<&2, B32.Parsed>:
  +r = xors(chk, state(hrp, data))
  B32.match.variant(B32.eqs(r, B32.constant(B32.Bech32{})), B32.eqs(r, B32.constant(B32.Bech32m{})), hrp, data)

def split6(ok: Bool, +hrp: String, +ds: List<&2, Nat>) -> Maybe<&2, B32.Parsed>:
  match ok:
    case False{}:
      None{}
    case True{}:
      +n = Nat.sub(List.length(&2, Nat, ds), 6n)
      verify(hrp, List.take(&2, Nat, ds, n), List.drop(&2, Nat, ds, n))

def parts(+hrp: String, m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, B32.Parsed>:
  match m:
    case None{}:
      None{}
    case Some{+ds}:
      split6(Nat.is_le(6n, List.length(&2, Nat, ds)), hrp, ds)

def checked(ok: Bool, +hrp: String, +rest: String) -> Maybe<&2, B32.Parsed>:
  match ok:
    case False{}:
      None{}
    case True{}:
      parts(hrp, digits(rest))

def after.cut(m: Maybe<&2, Cut>) -> Maybe<&2, B32.Parsed>:
  match m:
    case None{}:
      None{}
    case Some{Cut{+h, +r}}:
      checked(B32.valid_hrp(h), h, r)

def after.case(mixed: Bool, +s: String) -> Maybe<&2, B32.Parsed>:
  match mixed:
    case True{}:
      None{}
    case False{}:
      after.cut(cut(B32.lower(s)))

def after.len(ok: Bool, +s: String) -> Maybe<&2, B32.Parsed>:
  match ok:
    case False{}:
      None{}
    case True{}:
      after.case(Bool.and(B32.any.upper(s), B32.any.lower(s)), s)

def decode(+s: String) -> Maybe<&2, B32.Parsed>:
  after.len(Nat.is_le(B32.len(s), 90n), s)
