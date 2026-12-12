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

def colon(+w: U32) -> S.Clean(Chr{58}, Netip.v4.show(w)):
  %Equal.sym(String, Netip.v4.show(w), fields(left(w), middle.high(w), middle.low(w), right(w)), display(w)) : S.Clean(Chr{58}, _)
  clean.fields(left(w), middle.high(w), middle.low(w), right(w), 58, {==}, Inr{{==}})

def segments(+a: U32, +b: U32, +c: U32, +d: U32) ->
  {String.split(fields(a, b, c, d), sep()) == [U32.show(a), U32.show(b), U32.show(c), U32.show(d)] : List<&2, String>}:
  +s = sep()
  +as = U32.show(a)
  +bs = U32.show(b)
  +cs = U32.show(c)
  +ds = U32.show(d)
  +end = S.split.one(s, ds, Digit.clean(d, 46, Inl{{==}}))
  +part = S.split.field(s, cs, ds, [ds], Digit.clean(c, 46, Inl{{==}}), {==}, end)
  +rest = S.split.field(s, bs, add.field(c, ds), [cs, ds], Digit.clean(b, 46, Inl{{==}}), {==}, part)
  S.split.field(s, as, add.field(b, add.field(c, ds)), [bs, cs, ds], Digit.clean(a, 46, Inl{{==}}), {==}, rest)

def octet.bound(+n: U32, h: N.lt(U32.to_nat(n), 256n)) -> {U32.is_le(n, 255) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(n, 255), Nat.is_le(U32.to_nat(n), 255n), True{}, L.u32_is_le_nat(n, 255), N.le_of_lt_succ(U32.to_nat(n), 255n, h))

def low.bound(+w: U32) -> {U32.is_le(U32.and(w, 255), 255) == True{} : Bool}:
  octet.bound(U32.and(w, 255), F.mask_lt(w, 8))

def high.bound(+w: U32) -> {U32.is_le(left(w), 255) == True{} : Bool}:
  octet.bound(left(w), W.upper.fits(w, 24, 8n, {==}, {==}))

def packed(+a: U32, +b: U32, +c: U32, +d: U32) -> U32:
  U32.add(U32.add(U32.add(U32.mul(a, 16777216), U32.mul(b, 65536)), U32.mul(c, 256)), d)

def parse.parts(+a: U32, +b: U32, +c: U32, +d: U32,
  ha: {U32.is_le(a, 255) == True{} : Bool}, hb: {U32.is_le(b, 255) == True{} : Bool}, hc: {U32.is_le(c, 255) == True{} : Bool}, hd: {U32.is_le(d, 255) == True{} : Bool}) ->
  {Netip.v4.parts([U32.show(a), U32.show(b), U32.show(c), U32.show(d)]) == Some{packed(a, b, c, d)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Netip.octet(U32.show(a)), Some{a}, Octet.parse(a, ha)) :
    {Maybe.bind(&2, U32, U32, _, z => Maybe.bind(&2, U32, U32, Netip.octet(U32.show(b)), y => Maybe.bind(&2, U32, U32, Netip.octet(U32.show(c)), x => Maybe.bind(&2, U32, U32, Netip.octet(U32.show(d)), w => Some{packed(z, y, x, w)})))) == Some{packed(a, b, c, d)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Netip.octet(U32.show(b)), Some{b}, Octet.parse(b, hb)) :
    {Maybe.bind(&2, U32, U32, _, y => Maybe.bind(&2, U32, U32, Netip.octet(U32.show(c)), x => Maybe.bind(&2, U32, U32, Netip.octet(U32.show(d)), w => Some{packed(a, y, x, w)}))) == Some{packed(a, b, c, d)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Netip.octet(U32.show(c)), Some{c}, Octet.parse(c, hc)) :
    {Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Netip.octet(U32.show(d)), w => Some{packed(a, b, x, w)})) == Some{packed(a, b, c, d)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Netip.octet(U32.show(d)), Some{d}, Octet.parse(d, hd)) :
    {Maybe.bind(&2, U32, U32, _, w => Some{packed(a, b, c, w)}) == Some{packed(a, b, c, d)} : Maybe<&2, U32>}
  {==}

def word(+w: U32) -> {Netip.v4.word(Netip.v4.show(w)) == Some{w} : Maybe<&2, U32>}:
  +a = left(w)
  +b = middle.high(w)
  +c = middle.low(w)
  +d = right(w)
  %Equal.sym(String, Netip.v4.show(w), fields(a, b, c, d), display(w)) : {Netip.v4.word(_) == Some{w} : Maybe<&2, U32>}
  %Equal.sym(List<&2, String>, String.split(fields(a, b, c, d), sep()), [U32.show(a), U32.show(b), U32.show(c), U32.show(d)], segments(a, b, c, d)) :
    {Netip.v4.parts(_) == Some{w} : Maybe<&2, U32>}
  +e = parse.parts(a, b, c, d, high.bound(w), low.bound(U32.shrn(w, 16n)), low.bound(U32.shrn(w, 8n)), low.bound(w))
  +x = Netip.v4.parts([U32.show(a), U32.show(b), U32.show(c), U32.show(d)])
  Equal.trans(Maybe<&2, U32>, x, Some{packed(a, b, c, d)}, Some{w}, e,
    Equal.cong(U32, Maybe<&2, U32>, k => Some{k}, packed(a, b, c, d), w, V.pack(w)))

def parse(+w: U32) -> {Netip.parse(Netip.show(Netip.V4{w})) == Some{Netip.V4{w}} : Maybe<&2, Netip.Addr>}:
  +s = Netip.v4.show(w)
  %Equal.sym(Bool, String.contains(s, ":"), False{}, S.contains.none(Chr{58}, s, colon(w))) :
    {Netip.parse.fam(_, s) == Some{Netip.V4{w}} : Maybe<&2, Netip.Addr>}
  Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Addr>, u => Netip.v4.wrap(u), Netip.v4.word(s), Some{w}, word(w))
