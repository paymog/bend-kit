import Base
import ./netip.bend as Netip
import ./show-digit-proof.bend as Digit
import ./show-octet-proof.bend as Octet
import ./show-string-proof.bend as S
import ./show-v4-word-proof.bend as V
import ./show-word-proof.bend as W
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def sep() -> Char:
  Chr{46}

def add.field(+x: U32, tail: String) -> String:
  String.append(U32.show(x), SCon{sep(), tail})

def fields(+a: U32, +b: U32, +c: U32, +d: U32) -> String:
  add.field(a, add.field(b, add.field(c, U32.show(d))))

def align(+a: String, +b: String, +c: String, +d: String) ->
  {a ++ "." ++ b ++ "." ++ c ++ "." ++ d == String.append(a, SCon{sep(), String.append(b, SCon{sep(), String.append(c, SCon{sep(), d})})}) : String}:
  {==}

def left(+w: U32) -> U32:
  U32.shrn(w, 24n)

def middle.high(+w: U32) -> U32:
  U32.and(U32.shrn(w, 16n), 255)

def middle.low(+w: U32) -> U32:
  U32.and(U32.shrn(w, 8n), 255)

def right(+w: U32) -> U32:
  U32.and(w, 255)

def display(+w: U32) -> {Netip.v4.show(w) == fields(left(w), middle.high(w), middle.low(w), right(w)) : String}:
  align(U32.show(left(w)), U32.show(middle.high(w)), U32.show(middle.low(w)), U32.show(right(w)))

def clean.field(+x: U32, +t: String, +c: U32, differ: {Char.is_eq(sep(), Chr{c}) == False{} : Bool},
  a: S.Clean(Chr{c}, U32.show(x)), b: S.Clean(Chr{c}, t)) -> S.Clean(Chr{c}, add.field(x, t)):
  S.append.clean(Chr{c}, U32.show(x), SCon{sep(), t}, a, (differ, b))

def clean.fields(+a: U32, +b: U32, +c: U32, +d: U32, +sep_code: U32, +different: {Char.is_eq(sep(), Chr{sep_code}) == False{} : Bool},
  +outside: Digit.DigitOther(sep_code)) -> S.Clean(Chr{sep_code}, fields(a, b, c, d)):
  clean.field(a, add.field(b, add.field(c, U32.show(d))), sep_code, different, Digit.clean(a, sep_code, outside),
    clean.field(b, add.field(c, U32.show(d)), sep_code, different, Digit.clean(b, sep_code, outside),
      clean.field(c, U32.show(d), sep_code, different, Digit.clean(c, sep_code, outside), Digit.clean(d, sep_code, outside))))

def slash(+w: U32) -> S.Clean(Chr{47}, Netip.v4.show(w)):
  %Equal.sym(String, Netip.v4.show(w), fields(left(w), middle.high(w), middle.low(w), right(w)), display(w)) : S.Clean(Chr{47}, _)
  clean.fields(left(w), middle.high(w), middle.low(w), right(w), 47, {==}, Inl{{==}})



def octet.bound(+n: U32, h: N.lt(U32.to_nat(n), 256n)) -> {U32.is_le(n, 255) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(n, 255), Nat.is_le(U32.to_nat(n), 255n), True{}, L.u32_is_le_nat(n, 255), N.le_of_lt_succ(U32.to_nat(n), 255n, h))

def low.bound(+w: U32) -> {U32.is_le(U32.and(w, 255), 255) == True{} : Bool}:
  octet.bound(U32.and(w, 255), F.mask_lt(w, 8))

def high.bound(+w: U32) -> {U32.is_le(left(w), 255) == True{} : Bool}:
  octet.bound(left(w), W.upper.fits(w, 24, 8n, {==}, {==}))

def packed(+a: U32, +b: U32, +c: U32, +d: U32) -> U32:
  U32.add(U32.add(U32.add(U32.mul(a, 16777216), U32.mul(b, 65536)), U32.mul(c, 256)), d)

def digits(+x: U32, +st: Netip.State) ->
  {Netip.scan(U32.show(x), (st, Netip.Blank{})) == (st, S.field(U32.show(x))) : Netip.Cursor()}:
  S.scan(U32.show(x), st, Netip.Blank{}, Digit.clean(x, 46, Inl{{==}}), Digit.clean(x, 47, Inl{{==}}), Digit.clean(x, 58, Inr{{==}}))

def advance(+x: U32, +st: Netip.State, +t: String, h: {U32.is_le(x, 255) == True{} : Bool}) ->
  {Netip.scan(add.field(x, t), (st, Netip.Blank{})) == Netip.scan(t, (Netip.dot(st, Some{x}), Netip.Blank{})) : Netip.Cursor()}:
  +s = U32.show(x)
  +u : Netip.Cursor() = (st, Netip.Blank{})
  +v : Netip.Cursor() = (st, S.field(s))
  +tail : String = SCon{sep(), t}
  %Equal.sym(Netip.Cursor(), Netip.scan(add.field(x, t), u), Netip.scan(tail, v), S.followed(s, tail, u, v, digits(x, st))) :
    {_ == Netip.scan(t, (Netip.dot(st, Some{x}), Netip.Blank{})) : Netip.Cursor()}
  Equal.cong(Maybe<&2, U32>, Netip.Cursor(), m => Netip.scan(t, (Netip.dot(st, m), Netip.Blank{})), Octet.octet(s), Some{x}, Octet.parse(x, h))

def scan(+s: String, +w: Netip.Walk) -> Maybe<&2, Netip.Addr>:
  Netip.address(Netip.scan(s, (Netip.Groups{w}, Netip.Blank{})))

def parse.parts(+a: U32, +b: U32, +c: U32, +d: U32, +w: Netip.Walk,
  ha: {U32.is_le(a, 255) == True{} : Bool}, hb: {U32.is_le(b, 255) == True{} : Bool}, hc: {U32.is_le(c, 255) == True{} : Bool}, hd: {U32.is_le(d, 255) == True{} : Bool}) ->
  {scan(fields(a, b, c, d), w) == Netip.dotted(w, packed(a, b, c, d)) : Maybe<&2, Netip.Addr>}:
  +r = Netip.dotted(w, packed(a, b, c, d))
  +s = U32.show(d)
  +t = add.field(c, s)
  +u = add.field(b, t)
  +i : Netip.State = Netip.Groups{w}
  +j : Netip.State = Netip.Dots{w, 1n, 0, 0, a}
  +k : Netip.State = Netip.Dots{w, 2n, 0, a, b}
  +l : Netip.State = Netip.Dots{w, 3n, a, b, c}
  %Equal.sym(Netip.Cursor(), Netip.scan(fields(a, b, c, d), (i, Netip.Blank{})), Netip.scan(u, (j, Netip.Blank{})), advance(a, i, u, ha)) : {Netip.address(_) == r : Maybe<&2, Netip.Addr>}
  %Equal.sym(Netip.Cursor(), Netip.scan(u, (j, Netip.Blank{})), Netip.scan(t, (k, Netip.Blank{})), advance(b, j, t, hb)) : {Netip.address(_) == r : Maybe<&2, Netip.Addr>}
  %Equal.sym(Netip.Cursor(), Netip.scan(t, (k, Netip.Blank{})), Netip.scan(s, (l, Netip.Blank{})), advance(c, k, s, hc)) : {Netip.address(_) == r : Maybe<&2, Netip.Addr>}
  %Equal.sym(Netip.Cursor(), Netip.scan(s, (l, Netip.Blank{})), (l, S.field(s)), digits(d, l)) : {Netip.address(_) == r : Maybe<&2, Netip.Addr>}
  Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Addr>, m => Netip.last(w, a, b, c, m), Octet.octet(s), Some{d}, Octet.parse(d, hd))

def word(+w: U32, +st: Netip.Walk) -> {scan(Netip.v4.show(w), st) == Netip.dotted(st, w) : Maybe<&2, Netip.Addr>}:
  +a = left(w)
  +b = middle.high(w)
  +c = middle.low(w)
  +d = right(w)
  %Equal.sym(String, Netip.v4.show(w), fields(a, b, c, d), display(w)) : {scan(_, st) == Netip.dotted(st, w) : Maybe<&2, Netip.Addr>}
  %V.pack(w) : {scan(fields(a, b, c, d), st) == Netip.dotted(st, _) : Maybe<&2, Netip.Addr>}
  parse.parts(a, b, c, d, st, high.bound(w), low.bound(U32.shrn(w, 16n)), low.bound(U32.shrn(w, 8n)), low.bound(w))

def parse(+w: U32) -> {Netip.parse(Netip.show(Netip.V4{w})) == Some{Netip.V4{w}} : Maybe<&2, Netip.Addr>}:
  word(w, Netip.start())
