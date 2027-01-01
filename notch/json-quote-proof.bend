import Base
import ./notch.bend as N
import ./json-escape-switch-proof.bend as Switch
import ./json-line-model.bend as Model
import ./json-text-proof.bend as Utf
import ./json-escape-ascii-proof.bend as Ascii
import ./json-quote-high-proof.bend as High
import ../encoding/utf8-spec.bend as S
import ../json/json.bend as Json
import ../json/value-step-proof.bend as Seg
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../json/string-proof.bend as Text
import ../json/string-scan-proof.bend as Scan
import bend-mathlib@0.8.0.0/nat.bend as NatP

def control(ctl: Bool, +c: U32, +a: String, +b: String) ->
    {N.esc.ctl(ctl, c, a ++ b) == N.esc.ctl(ctl, c, a) ++ b : String}:
  match ctl:
    case True{}: {==}
    case False{}: {==}

def flags_suffix(q: Bool, b: Bool, n: Bool, r: Bool, t: Bool, +c: U32, +left: String, +right: String) ->
    {Switch.flags(q, b, n, r, t, c, left ++ right) == Switch.flags(q, b, n, r, t, c, left) ++ right : String}:
  match q b n r t:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} _ _: {==}
    case False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{}: control(U32.is_lt(c, 32), c, left, right)

def escape_suffix(+c: U32, +a: String, +b: String) -> {N.esc.c(c, a ++ b) == N.esc.c(c, a) ++ b : String}:
  +q = U32.is_eq(c, 34)
  +s = U32.is_eq(c, 92)
  +n = U32.is_eq(c, 10)
  +r = U32.is_eq(c, 13)
  +t = U32.is_eq(c, 9)
  %Equal.sym(String, N.esc.c(c, a ++ b), Switch.flags(q, s, n, r, t, c, a ++ b), Switch.rule(c, a ++ b)) : {_ == N.esc.c(c, a) ++ b : String}
  %Equal.sym(String, N.esc.c(c, a), Switch.flags(q, s, n, r, t, c, a), Switch.rule(c, a)) : {Switch.flags(q, s, n, r, t, c, a ++ b) == _ ++ b : String}
  flags_suffix(q, s, n, r, t, c, a, b)

def not_small(+c: U32, +k: U32, bound: NatP.lt(U32.to_nat(k), 128n), h: NatP.le(128n, U32.to_nat(c))) -> {U32.is_eq(c, k) == False{} : Bool}:
  Scan.ne.lit(c, k, NatP.lt_of_lt_of_le(U32.to_nat(k), 128n, U32.to_nat(c), bound, h))

def raw(+c: U32, +tail: String, +h: NatP.le(128n, U32.to_nat(c))) -> {N.esc.c(c, tail) == SCon{Chr{c}, tail} : String}:
  +q = U32.is_eq(c, 34)
  +b = U32.is_eq(c, 92)
  +n = U32.is_eq(c, 10)
  +r = U32.is_eq(c, 13)
  +t = U32.is_eq(c, 9)
  %Equal.sym(String, N.esc.c(c, tail), Switch.flags(q, b, n, r, t, c, tail), Switch.rule(c, tail)) : {_ == SCon{Chr{c}, tail} : String}
  %Equal.sym(Bool, q, False{}, not_small(c, 34, {==}, h)) : {Switch.flags(_, b, n, r, t, c, tail) == SCon{Chr{c}, tail} : String}
  %Equal.sym(Bool, b, False{}, not_small(c, 92, {==}, h)) : {Switch.flags(False{}, _, n, r, t, c, tail) == SCon{Chr{c}, tail} : String}
  %Equal.sym(Bool, n, False{}, not_small(c, 10, {==}, h)) : {Switch.flags(False{}, False{}, _, r, t, c, tail) == SCon{Chr{c}, tail} : String}
  %Equal.sym(Bool, r, False{}, not_small(c, 13, {==}, h)) : {Switch.flags(False{}, False{}, False{}, _, t, c, tail) == SCon{Chr{c}, tail} : String}
  %Equal.sym(Bool, t, False{}, not_small(c, 9, {==}, h)) : {Switch.flags(False{}, False{}, False{}, False{}, _, c, tail) == SCon{Chr{c}, tail} : String}
  %Equal.sym(Bool, U32.is_lt(c, 32), False{}, Scan.ge.lit(c, 32, NatP.le_trans(32n, 128n, U32.to_nat(c), {==}, h))) :
    {N.esc.ctl(_, c, tail) == SCon{Chr{c}, tail} : String}
  {==}

def Octets() -> Data:
  List<&2, U32>

def body(+s: String) -> Octets():
  Text.quoted.body(Model.utf8(s), Nil{})

def end() -> String:
  "\""

def ascii_step(+c: U32, +s: String, fit: NatP.lt(U32.to_nat(c), 128n),
    ih: {Model.utf8(N.esc(s, end())) == body(s) : Octets()}) ->
    {Model.utf8(N.esc.c(c, N.esc(s, end()))) == Text.emit(c, body(s)) : Octets()}:
  +left = N.esc.c(c, SNil{})
  +right = N.esc(s, end())
  +f = Model.utf8(left)
  +g = Model.utf8(right)
  +e = Text.emit(c, Nil{})
  %Equal.sym(String, N.esc.c(c, right), left ++ right, escape_suffix(c, SNil{}, right)) :
    {Model.utf8(_) == Text.emit(c, body(s)) : Octets()}
  %Equal.sym(Octets(), Model.utf8(left ++ right), List.append(&2, U32, f, g), Utf.append(left, right)) :
    {_ == Text.emit(c, body(s)) : Octets()}
  %Equal.sym(Octets(), f, e, Ascii.ascii(c, fit)) :
    {List.append(&2, U32, _, g) == Text.emit(c, body(s)) : Octets()}
  %Equal.sym(Octets(), g, body(s), ih) :
    {List.append(&2, U32, e, _) == Text.emit(c, body(s)) : Octets()}
  Equal.sym(Octets(), Text.emit(c, body(s)), List.append(&2, U32, e, body(s)),
    Seg.esc.app(Json.escape.role(c), c, Nil{}, body(s)))

def point_split(+c: U32, +rest: String) ->
    {Model.octets(S.point(False{}, c, rest)) ==
      List.append(&2, U32, Model.octets(S.point(False{}, c, SNil{})), Model.octets(rest)) : Octets()}:
  +x = S.point(False{}, c, SNil{})
  +e = Utf.point(False{}, c, SNil{}, rest)
  %Equal.sym(String, S.point(False{}, c, rest), x ++ rest, e) :
    {Model.octets(_) == List.append(&2, U32, Model.octets(x), Model.octets(rest)) : Octets()}
  Utf.octets(x, rest)

def high_step(+c: U32, +s: String, e: {U32.is_lt(c, 128) == False{} : Bool}, ge: NatP.le(128n, U32.to_nat(c)),
    ih: {Model.utf8(N.esc(s, end())) == body(s) : Octets()}) ->
    {Model.utf8(N.esc.c(c, N.esc(s, end()))) ==
      Text.quoted.body(Model.octets(S.point(False{}, c, S.encode(s))), Nil{}) : Octets()}:
  +right = N.esc(s, end())
  +chunk = Model.octets(S.point(False{}, c, SNil{}))
  +p = Model.octets(S.point(False{}, c, S.encode(s)))
  +q = List.append(&2, U32, chunk, Model.utf8(s))
  %Equal.sym(String, N.esc.c(c, right), SCon{Chr{c}, right}, raw(c, right, ge)) :
    {Model.utf8(_) == Text.quoted.body(p, Nil{}) : Octets()}
  %Equal.sym(Bool, U32.is_lt(c, 128), False{}, e) :
    {Model.octets(S.point(_, c, S.encode(right))) == Text.quoted.body(p, Nil{}) : Octets()}
  %Equal.sym(Octets(), Model.octets(S.point(False{}, c, S.encode(right))), List.append(&2, U32, chunk, Model.utf8(right)),
      point_split(c, S.encode(right))) : {_ == Text.quoted.body(p, Nil{}) : Octets()}
  %Equal.sym(Octets(), Model.utf8(right), body(s), ih) :
    {List.append(&2, U32, chunk, _) == Text.quoted.body(p, Nil{}) : Octets()}
  %Equal.sym(Octets(), p, q, point_split(c, S.encode(s))) :
    {List.append(&2, U32, chunk, body(s)) == Text.quoted.body(_, Nil{}) : Octets()}
  Equal.sym(Octets(), Text.quoted.body(q, Nil{}), List.append(&2, U32, chunk, body(s)),
    High.prefix(chunk, Model.utf8(s), High.utf8_high(c)))

def point_step(a: Bool, +c: U32, +s: String, +e: {U32.is_lt(c, 128) == a : Bool},
    ih: {Model.utf8(N.esc(s, end())) == body(s) : Octets()}) ->
    {Model.utf8(N.esc.c(c, N.esc(s, end()))) == Text.quoted.body(Model.octets(S.point(a, c, S.encode(s))), Nil{}) : Octets()}:
  match a:
    case True{}:
      ascii_step(c, s, Scan.nat.lt(c, 128, e), ih)
    case False{}:
      +ne = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), 128n), U32.is_lt(c, 128), False{},
        Equal.sym(Bool, U32.is_lt(c, 128), Nat.is_lt(U32.to_nat(c), 128n), L.u32_is_lt_nat(c, 128)), e)
      high_step(c, s, e, NatP.le_of_not_lt(U32.to_nat(c), 128n, ne), ih)

def escaped(+s: String) -> {Model.utf8(N.esc(s, end())) == body(s) : Octets()}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}: point_step(U32.is_lt(c, 128), c, t, {==}, escaped(t))

def quote(+s: String) -> {Model.utf8(N.quote(s)) == Text.quoted(Model.utf8(s), Nil{}) : Octets()}:
  Equal.cong(Octets(), Octets(), x => 34 <> x, Model.utf8(N.esc(s, end())), body(s), escaped(s))
