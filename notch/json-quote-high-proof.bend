import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import ../bits/field-proof.bend as F
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as A
import ../json/string-proof.bend as Text
import ../json/string-scan-proof.bend as Scan
import ../json/json.bend as Json
import ./json-line-model.bend as Model

def half_bound(w: U32, +half: Nat, eq: {L.pow2(31n) == half : Nat}) -> N.lt(U32.to_nat(U32.shr(w)), half):
  match w:
    case U32{WCon{x, +t}}:
      %Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), F.pad_nat(31n, t)) : N.lt(_, half)
      %eq : N.lt(Word.to_nat(31n, t), _)
      L.word_to_nat_lt(31n, t)

def fit_sum(+a: Nat, +b: Nat, +half: Nat, +limit: Nat, eq: {Nat.double(half) == limit : Nat}, ha: N.lt(a, half), hb: N.lt(b, half)) -> N.lt(Nat.add(a, b), limit):
  %eq : N.lt(Nat.add(a, b), _)
  %Equal.sym(Nat, Nat.double(half), Nat.add(half, half), N.double_eq_add(half)) : N.lt(Nat.add(a, b), _)
  N.lt_of_le_of_lt(Nat.add(a, b), Nat.add(half, b), Nat.add(half, half),
    N.add_le_add_right(a, half, b, N.le_of_lt(a, half, ha)), N.add_lt_add_left(b, half, half, hb))

def tag_high(+w: U32, +tag: U32, +half: Nat, +limit: Nat,
    e: {L.pow2(31n) == half : Nat}, m: {limit == L.pow2(32n) : Nat}, d: {Nat.double(half) == limit : Nat},
    +lower: N.le(128n, U32.to_nat(tag)), upper: N.lt(U32.to_nat(tag), half)) -> N.le(128n, U32.to_nat(U32.add(tag, U32.shr(w)))):
  +x = U32.shr(w)
  +a = U32.to_nat(tag)
  +b = U32.to_nat(x)
  e0 : {U32.to_nat(U32.add(tag, x)) == Nat.add(a, b) : Nat} = A.add.bounded(tag, x, limit, m, fit_sum(a, b, half, limit, d, upper, half_bound(w, half, e)))
  %Equal.sym(Nat, U32.to_nat(U32.add(tag, x)), Nat.add(a, b), e0) : N.le(128n, _)
  N.le_trans(128n, a, Nat.add(a, b), lower, N.le_add_right(a, b))

def twice(+k: Nat) -> {Nat.double(L.pow2(k)) == L.pow2(1n+k) : Nat}:
  {==}

def high(+w: U32, +tag_word: U32, lo: N.le(128n, U32.to_nat(U32.shr(tag_word)))) ->
    N.le(128n, U32.to_nat(U32.add(U32.shr(tag_word), U32.shr(w)))):
  tag_high(w, U32.shr(tag_word), L.pow2(31n), L.pow2(32n), {==}, {==}, twice(31n), lo, half_bound(tag_word, L.pow2(31n), {==}))

def digit(+c: U32, +k: Nat) -> N.le(128n, U32.to_nat(S.digit(c, k))):
  +v = U32.shrn(c, k)
  +d = S.digit(v, 0n)
  A.le.nat(128, d, B.eq_true_of_and_left(U32.is_le(128, d), U32.is_le(d, 191), A.digit.ok(v)))

def raw(+c: U32, +tail: List<&2, U32>, h: N.le(128n, U32.to_nat(c))) -> {Text.emit(c, tail) == c <> tail : List<&2, U32>}:
  %Equal.sym(Json.Escape, Json.escape.role(c), Json.Raw{}, Scan.role.high(c, h)) : {Text.emit.of(_, c, tail) == c <> tail : List<&2, U32>}
  {==}

def body_step(+c: U32, +rest: List<&2, U32>, h: N.le(128n, U32.to_nat(c))) -> {Text.quoted.body(c <> rest, Nil{}) == c <> Text.quoted.body(rest, Nil{}) : List<&2, U32>}:
  raw(c, Text.quoted.body(rest, Nil{}), h)

def High(xs: List<&2, U32>) -> Type:
  match xs:
    case Nil{}: Unit
    case c <> t: N.le(128n, U32.to_nat(c)) & High(t)

def prefix(xs: List<&2, U32>, +rest: List<&2, U32>, h: High(xs)) ->
    {Text.quoted.body(List.append(&2, U32, xs, rest), Nil{}) == List.append(&2, U32, xs, Text.quoted.body(rest, Nil{})) : List<&2, U32>}:
  match xs:
    case Nil{}: {==}
    case +c <> +t:
      (one, more) = h
      +x = List.append(&2, U32, t, rest)
      %Equal.sym(List<&2, U32>, Text.quoted.body(c <> x, Nil{}), c <> Text.quoted.body(x, Nil{}), body_step(c, x, one)) :
        {_ == c <> List.append(&2, U32, t, Text.quoted.body(rest, Nil{})) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, v => c <> v, Text.quoted.body(x, Nil{}), List.append(&2, U32, t, Text.quoted.body(rest, Nil{})), prefix(t, rest, more))

def p3(small: Bool, +c: U32) -> High(Model.octets(S.point.three(small, c, SNil{}))):
  match small:
    case True{}: (high(U32.shrn(c, 11n), 448, {==}), digit(c, 6n), digit(c, 0n), Unit{})
    case False{}: (high(U32.shrn(c, 17n), 480, {==}), digit(c, 12n), digit(c, 6n), digit(c, 0n), Unit{})

def p2(small: Bool, +c: U32) -> High(Model.octets(S.point.two(small, c, SNil{}))):
  match small:
    case True{}: (high(U32.shrn(c, 5n), 384, {==}), digit(c, 0n), Unit{})
    case False{}: p3(U32.is_lt(c, 65536), c)

def utf8_high(+c: U32) -> High(Model.octets(S.point(False{}, c, SNil{}))):
  p2(U32.is_lt(c, 2048), c)
