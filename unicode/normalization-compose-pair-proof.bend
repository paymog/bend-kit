import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./tables.bend as T
import ./composition-certificate.bend as Table
import ./normalization-pair-proof.bend as P
import ./normalization-hangul-arithmetic-proof.bend as A
import ./normalization-hangul-lv-proof.bend as LV
import ./normalization-hangul-lvt-proof.bend as LVT

def left(x: Bool, y: Bool, e: {Bool.and(x, y) == True{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}: {==}
    case False{}: e

def right(x: Bool, y: Bool, e: {Bool.and(x, y) == True{} : Bool}) -> {y == True{} : Bool}:
  match x:
    case True{}: e
    case False{}: Empty.absurd({y == True{} : Bool}, N.internal_false_ne_true(e))

def zero(+v: U32, e: {U32.is_eq(v, 0) == True{} : Bool}) -> {v == 0 : U32}:
  L.u32_to_nat_inj(v, 0, N.eq_of_is_eq(U32.to_nat(v), 0n, (%L.u32_is_eq_nat(v, 0) : {_ == True{} : Bool}; e)))

def syllable_test(+a: U32, +b: U32) -> Bool:
  +s = U32.sub(a, 44032)
  +t = U32.sub(b, 4519)
  Bool.and(Bool.and(U32.is_lt(s, 11172), U32.is_eq(U32.mod(s, 28), 0)), Bool.and(U32.is_lt(0, t), U32.is_lt(t, 28)))

def trailing(ok: Bool, +a: U32, +b: U32, +e: {syllable_test(a, b) == ok : Bool}) -> P.Verified(a, b, U.hangul.lvt(ok, a, U32.sub(b, 4519))):
  match ok:
    case False{}:
      %Equal.sym(U32, U32.add(4519, U32.sub(b, 4519)), b, A.readd(b, 4519)) : P.Verified(a, b, T.comp(_, a))
      Table.pairs(a, b)
    case True{}:
      +s = U32.sub(a, 44032)
      +t = U32.sub(b, 4519)
      +u = U32.is_lt(s, 11172)
      +v = U32.is_eq(U32.mod(s, 28), 0)
      +x = U32.is_lt(0, t)
      +y = U32.is_lt(t, 28)
      +ab = Bool.and(u, v)
      +cd = Bool.and(x, y)
      +head = left(ab, cd, e)
      +tail = right(ab, cd, e)
      LVT.lvt(a, b, left(u, v, head), zero(U32.mod(s, 28), right(u, v, head)), left(x, y, tail), right(x, y, tail))

def primary(ok: Bool, +a: U32, +b: U32, +e: {Bool.and(U32.is_lt(U32.sub(a, 4352), 19), U32.is_lt(U32.sub(b, 4449), 21)) == ok : Bool}) -> P.Verified(a, b, U.hangul.lv(ok, a, b)):
  match ok:
    case False{}: trailing(syllable_test(a, b), a, b, {==})
    case True{}:
      +a0 = U32.is_lt(U32.sub(a, 4352), 19)
      +b0 = U32.is_lt(U32.sub(b, 4449), 21)
      LV.lv(a, b, left(a0, b0, e), right(a0, b0, e))

def compose(+a: U32, +b: U32) -> P.Verified(a, b, U.compose(a, b)):
  primary(Bool.and(U32.is_lt(U32.sub(a, 4352), 19), U32.is_lt(U32.sub(b, 4449), 21)), a, b, {==})
