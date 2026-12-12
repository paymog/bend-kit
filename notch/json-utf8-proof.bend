import Base
import ./json-line-model.bend as M
import ./json-utf8-payload-proof.bend as P
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as A
import ../encoding/utf8-roundtrip-proof.bend as Enc
import ../json/json.bend as Json
import ../json/value-model.bend as V
import ../json/string-scan-proof.bend as Scan
import ../bits/field-proof.bend as F
import ../bytes/append-proof.bend as Packed

def and(+a: Bool, +b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ea) : {Bool.and(_, b) == True{} : Bool}
  eb

def Width(+b0: U32, +b1: U32, +b2: U32, +b3: U32, +w: U32) -> Data:
  {V.width(Json.utf8.n(b0, b1, b2, b3)) == w : U32}

def width2(+a: U32, +b: U32, +c: U32, lo: {U32.is_le(192, a) == True{} : Bool}, hi: {U32.is_lt(a, 224) == True{} : Bool},
    cont: {Json.cont(b) == True{} : Bool}, val: {Json.utf8.c2(a, b) == c : U32}, fit: {U32.is_le(128, c) == True{} : Bool}) -> Width(a, b, 256, 256, 2):
  +p = Json.utf8.c2(a, b)
  +hp : {U32.is_le(128, p) == True{} : Bool} = (%Equal.sym(U32, p, c, val) : {U32.is_le(128, _) == True{} : Bool}; fit)
  +x = U32.is_le(192, a)
  +y = U32.is_lt(a, 224)
  +z = Json.cont(b)
  +ok = and(Bool.and(Bool.and(x, y), z), U32.is_le(128, p), and(Bool.and(x, y), z, and(x, y, lo, hi), cont), hp)
  %Equal.sym(Bool, Json.utf8.ok2(a, b), True{}, ok) :
    {V.width(Bool.pick(Json.Cp, _, Json.Cp{p, 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, 256), Json.Cp{Json.utf8.c3(a, b, 256), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, 256, 256), Json.Cp{Json.utf8.c4(a, b, 256, 256), 4}, Json.Cp{0, 0})))) == 2 : U32}
  {==}

def lead2(+c: U32, +lo: {U32.is_le(128, c) == True{} : Bool}, hi: {U32.is_le(c, 2047) == True{} : Bool}) ->
    Width(U32.add(192, U32.shrn(c, 6n)), S.digit(c, 0n), 256, 256, 2):
  +q = U32.shrn(c, 6n)
  +b = U32.add(192, q)
  +lq = A.shift6.le(128, c, lo)
  +hq = A.shift6.le(c, 2047, hi)
  +add = A.tag.nat(192, q, 31, hq, {==})
  +l = A.le.tag(192, q, 2, 194, lq, {==}, add)
  +h = A.tag.le(192, q, 31, 223, hq, {==}, add)
  +p = A.tag.payload(192, q, 5, 6n, 32n, {==}, {==}, {==}, A.lt.nat(q, 32, A.le.succ(q, 32, 31, {==}, {==}, hq)), add)
  width2(b, S.digit(c, 0n), c, A.le.trans(192, 194, b, {==}, l), A.le.under(b, 223, 224, h, {==}), P.continuation(c, 0n), P.payload2(c, b, p), lo)

def skip2(+a: U32, +b: U32, ge: {U32.is_le(224, a) == True{} : Bool}) -> {Json.utf8.ok2(a, b) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, 224), False{}, A.not.lt(a, 224, ge)) :
    {Bool.and(Bool.and(Bool.and(U32.is_le(192, a), _), Json.cont(b)), U32.is_le(128, Json.utf8.c2(a, b))) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_le(192, a), False{}), False{}, F.and_false(U32.is_le(192, a))) :
    {Bool.and(Bool.and(_, Json.cont(b)), U32.is_le(128, Json.utf8.c2(a, b))) == False{} : Bool}
  {==}

def or_right(p: Bool) -> {Bool.or(p, True{}) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

def surrogate(p: Bool, q: Bool, +c: U32, ep: {U32.is_le(c, 55295) == p : Bool}, eq: {U32.is_le(57344, c) == q : Bool}, both: {Bool.or(p, q) == True{} : Bool}) ->
    {Bool.or(U32.is_lt(c, 55296), U32.is_lt(57343, c)) == True{} : Bool}:
  match p q:
    case True{} _:
      %Equal.sym(Bool, U32.is_lt(c, 55296), True{}, A.le.under(c, 55295, 55296, ep, {==})) : {Bool.or(_, U32.is_lt(57343, c)) == True{} : Bool}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_lt(57343, c), True{}, A.le.over(57343, 57344, c, {==}, eq)) : {Bool.or(U32.is_lt(c, 55296), _) == True{} : Bool}
      or_right(U32.is_lt(c, 55296))
    case False{} False{}:
      Empty.absurd({Bool.or(U32.is_lt(c, 55296), U32.is_lt(57343, c)) == True{} : Bool}, Scan.false_true(both))

def ok3(+a: U32, +b: U32, +d: U32, +c: U32, +lo: {U32.is_le(224, a) == True{} : Bool}, hi: {U32.is_lt(a, 240) == True{} : Bool},
    cb: {Json.cont(b) == True{} : Bool}, cd: {Json.cont(d) == True{} : Bool}, val: {Json.utf8.c3(a, b, d) == c : U32},
    fit: {U32.is_le(2048, c) == True{} : Bool}, ns: {Bool.or(U32.is_le(c, 55295), U32.is_le(57344, c)) == True{} : Bool}) -> {Json.utf8.ok3(a, b, d) == True{} : Bool}:
  +p = Json.utf8.c3(a, b, d)
  %Equal.sym(U32, p, c, val) : {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Json.cont(d), U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b)), U32.is_le(2048, _)), Bool.or(U32.is_lt(_, 55296), U32.is_lt(57343, _))) == True{} : Bool}
  +x = Bool.and(Json.cont(d), U32.is_le(224, a))
  +y = Bool.and(x, U32.is_lt(a, 240))
  +z = Bool.and(y, Json.cont(b))
  +w = Bool.and(z, U32.is_le(2048, c))
  +ew = and(z, U32.is_le(2048, c), and(y, Json.cont(b),
    and(x, U32.is_lt(a, 240), and(Json.cont(d), U32.is_le(224, a), cd, lo), hi), cb), fit)
  and(w, Bool.or(U32.is_lt(c, 55296), U32.is_lt(57343, c)), ew,
    surrogate(U32.is_le(c, 55295), U32.is_le(57344, c), c, {==}, {==}, ns))

def width3(+a: U32, +b: U32, +d: U32, e2: {Json.utf8.ok2(a, b) == False{} : Bool}, e3: {Json.utf8.ok3(a, b, d) == True{} : Bool}) -> Width(a, b, d, 256, 3):
  +q : Json.Cp = Json.Cp{Json.utf8.c3(a, b, d), 3}
  +n = Bool.pick(Json.Cp, Json.utf8.ok4(a, b, d, 256), Json.Cp{Json.utf8.c4(a, b, d, 256), 4}, Json.Cp{0, 0})
  %Equal.sym(Bool, Json.utf8.ok2(a, b), False{}, e2) : {V.width(Bool.pick(Json.Cp, _, Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, d), q, n))) == 3 : U32}
  %Equal.sym(Bool, Json.utf8.ok3(a, b, d), True{}, e3) : {V.width(Bool.pick(Json.Cp, _, q, n)) == 3 : U32}
  {==}

def lead3(+c: U32, +lo: {U32.is_le(2048, c) == True{} : Bool}, hi: {U32.is_le(c, 65535) == True{} : Bool},
    ns: {Bool.or(U32.is_le(c, 55295), U32.is_le(57344, c)) == True{} : Bool}) -> Width(U32.add(224, U32.shrn(c, 12n)), S.digit(c, 6n), S.digit(c, 0n), 256, 3):
  +q = U32.shrn(c, 12n)
  +a = U32.add(224, q)
  +b = S.digit(c, 6n)
  +d = S.digit(c, 0n)
  +lq = A.shift12.le(2048, c, lo)
  +hq = A.shift12.le(c, 65535, hi)
  +add = A.tag.nat(224, q, 15, hq, {==})
  +l = A.le.tag(224, q, 0, 224, lq, {==}, add)
  +h = A.tag.le(224, q, 15, 239, hq, {==}, add)
  +p = A.tag.payload(224, q, 4, 14n, 16n, {==}, {==}, {==}, A.lt.nat(q, 16, A.le.succ(q, 16, 15, {==}, {==}, hq)), add)
  width3(a, b, d, skip2(a, b, l), ok3(a, b, d, c, l, A.le.under(a, 239, 240, h, {==}), P.continuation(c, 6n), P.continuation(c, 0n), P.payload3(c, a, p), lo, ns))

def skip3(+a: U32, +b: U32, +c: U32, ge: {U32.is_le(240, a) == True{} : Bool}) -> {Json.utf8.ok3(a, b, c) == False{} : Bool}:
  +x = Bool.and(Json.cont(c), U32.is_le(224, a))
  +p = Json.utf8.c3(a, b, c)
  %Equal.sym(Bool, U32.is_lt(a, 240), False{}, A.not.lt(a, 240, ge)) :
    {Bool.and(Bool.and(Bool.and(Bool.and(x, _), Json.cont(b)), U32.is_le(2048, p)), Bool.or(U32.is_lt(p, 55296), U32.is_lt(57343, p))) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(x, False{}), False{}, F.and_false(x)) :
    {Bool.and(Bool.and(Bool.and(_, Json.cont(b)), U32.is_le(2048, p)), Bool.or(U32.is_lt(p, 55296), U32.is_lt(57343, p))) == False{} : Bool}
  {==}

def ok4(+a: U32, +b: U32, +d: U32, +z: U32, +c: U32, lo: {U32.is_le(240, a) == True{} : Bool}, hi: {U32.is_lt(a, 248) == True{} : Bool},
    cb: {Json.cont(b) == True{} : Bool}, cd: {Json.cont(d) == True{} : Bool}, cz: {Json.cont(z) == True{} : Bool}, val: {Json.utf8.c4(a, b, d, z) == c : U32},
    l: {U32.is_le(65536, c) == True{} : Bool}, h: {U32.is_le(c, 1114111) == True{} : Bool}) -> {Json.utf8.ok4(a, b, d, z) == True{} : Bool}:
  +p = Json.utf8.c4(a, b, d, z)
  +q = Bool.and(Json.cont(z), Json.cont(d))
  +r = Bool.and(q, U32.is_le(240, a))
  +s = Bool.and(r, U32.is_lt(a, 248))
  +t = Bool.and(s, Json.cont(b))
  +eq = and(Json.cont(z), Json.cont(d), cz, cd)
  +er = and(q, U32.is_le(240, a), eq, lo)
  +es = and(r, U32.is_lt(a, 248), er, hi)
  +et = and(s, Json.cont(b), es, cb)
  %Equal.sym(U32, p, c, val) : {Bool.and(Bool.and(t, U32.is_le(65536, _)), U32.is_le(_, 1114111)) == True{} : Bool}
  and(Bool.and(t, U32.is_le(65536, c)), U32.is_le(c, 1114111), and(t, U32.is_le(65536, c), et, l), h)

def width4(+a: U32, +b: U32, +d: U32, +z: U32, e2: {Json.utf8.ok2(a, b) == False{} : Bool},
    e3: {Json.utf8.ok3(a, b, d) == False{} : Bool}, e4: {Json.utf8.ok4(a, b, d, z) == True{} : Bool}) -> Width(a, b, d, z, 4):
  +n = Bool.pick(Json.Cp, Json.utf8.ok4(a, b, d, z), Json.Cp{Json.utf8.c4(a, b, d, z), 4}, Json.Cp{0, 0})
  %Equal.sym(Bool, Json.utf8.ok2(a, b), False{}, e2) : {V.width(Bool.pick(Json.Cp, _, Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, d), Json.Cp{Json.utf8.c3(a, b, d), 3}, n))) == 4 : U32}
  %Equal.sym(Bool, Json.utf8.ok3(a, b, d), False{}, e3) : {V.width(Bool.pick(Json.Cp, _, Json.Cp{Json.utf8.c3(a, b, d), 3}, n)) == 4 : U32}
  %Equal.sym(Bool, Json.utf8.ok4(a, b, d, z), True{}, e4) : {V.width(Bool.pick(Json.Cp, _, Json.Cp{Json.utf8.c4(a, b, d, z), 4}, Json.Cp{0, 0})) == 4 : U32}
  {==}

def lead4(+c: U32, +lo: {U32.is_le(65536, c) == True{} : Bool}, +hi: {U32.is_le(c, 1114111) == True{} : Bool}) ->
    Width(U32.add(240, U32.shrn(c, 18n)), S.digit(c, 12n), S.digit(c, 6n), S.digit(c, 0n), 4):
  +q = U32.shrn(c, 18n)
  +a = U32.add(240, q)
  +b = S.digit(c, 12n)
  +d = S.digit(c, 6n)
  +z = S.digit(c, 0n)
  +lq = A.shift18.le(65536, c, lo)
  +hq = A.shift18.le(c, 1114111, hi)
  +add = A.tag.nat(240, q, 4, hq, {==})
  +l = A.le.tag(240, q, 0, 240, lq, {==}, add)
  +h = A.tag.le(240, q, 4, 244, hq, {==}, add)
  +p = A.tag.payload(240, q, 3, 30n, 8n, {==}, {==}, {==}, A.lt.nat(q, 8, A.le.under(q, 4, 8, hq, {==})), add)
  width4(a, b, d, z, skip2(a, b, A.le.trans(224, 240, a, {==}, l)), skip3(a, b, d, l),
    ok4(a, b, d, z, c, l, A.le.under(a, 244, 248, h, {==}), P.continuation(c, 12n), P.continuation(c, 6n), P.continuation(c, 0n), P.payload4(c, a, p), lo, hi))

def three(small: Bool, +c: U32, +s: String, ec: {U32.is_lt(c, 65536) == small : Bool},
    lo: {U32.is_le(2048, c) == True{} : Bool}, hi: {U32.is_le(c, 1114111) == True{} : Bool},
    ns: {Bool.or(U32.is_le(c, 55295), U32.is_le(57344, c)) == True{} : Bool}, tail: V.Utf8<M.octets(s)>) ->
    V.Utf8<M.octets(S.point.three(small, c, s))>:
  match small:
    case True{}:
      V.Utf8Three{U32.add(224, U32.shrn(c, 12n)), S.digit(c, 6n), S.digit(c, 0n), M.octets(s), {==},
        lead3(c, lo, A.lt.prev(c, 65536, 65535, {==}, {==}, ec), ns), tail}
    case False{}:
      V.Utf8Four{U32.add(240, U32.shrn(c, 18n)), S.digit(c, 12n), S.digit(c, 6n), S.digit(c, 0n), M.octets(s), {==},
        lead4(c, A.not.lt.le(c, 65536, ec), hi), tail}

def two(small: Bool, +c: U32, +s: String, ec: {U32.is_lt(c, 2048) == small : Bool},
    lo: {U32.is_le(128, c) == True{} : Bool}, hi: {U32.is_le(c, 1114111) == True{} : Bool},
    ns: {Bool.or(U32.is_le(c, 55295), U32.is_le(57344, c)) == True{} : Bool}, tail: V.Utf8<M.octets(s)>) ->
    V.Utf8<M.octets(S.point.two(small, c, s))>:
  match small:
    case True{}:
      V.Utf8Two{U32.add(192, U32.shrn(c, 6n)), S.digit(c, 0n), M.octets(s), {==}, lead2(c, lo, A.lt.prev(c, 2048, 2047, {==}, {==}, ec)), tail}
    case False{}:
      three(U32.is_lt(c, 65536), c, s, {==}, A.not.lt.le(c, 2048, ec), hi, ns, tail)

def point(ascii: Bool, +c: U32, +s: String, ec: {U32.is_lt(c, 128) == ascii : Bool},
    sc: S.scalar(c), tail: V.Utf8<M.octets(s)>) -> V.Utf8<M.octets(S.point(ascii, c, s))>:
  match ascii:
    case True{}: V.Utf8One{c, M.octets(s), {==}, ec, tail}
    case False{}:
      (hi, ns) = sc
      two(U32.is_lt(c, 2048), c, s, {==}, A.not.lt.le(c, 128, ec), hi, ns, tail)

def utf8(+s: String, h: S.scalars(s)) -> V.Utf8<M.utf8(s)>:
  match s:
    case SNil{}: V.Utf8End{{==}}
    case SCon{Chr{+c}, +t}:
      (hc, ht) = h
      point(U32.is_lt(c, 128), c, S.encode(t), {==}, hc, utf8(t, ht))

def first(s: String) -> U32:
  match s:
    case SNil{}: 0
    case SCon{Chr{c}, _}: c

def rest(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{_, t}: t

def octets(+s: String, +e: {Packed.mask(s) == s : String}) -> V.octets(M.octets(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +tail}:
      +str = {SCon{Chr{c}, tail} : String}
      (Equal.cong(String, U32, first, Packed.mask(str), str, e),
        octets(tail, Equal.cong(String, String, rest, Packed.mask(str), str, e)))

def text(+s: String, +valid: S.scalars(s)) -> V.Text.valid(M.utf8(s)):
  (octets(S.encode(s), Enc.mask(s, valid)), utf8(s, valid))
