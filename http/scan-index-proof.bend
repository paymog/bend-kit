import Base
import ./pure.bend as H
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/word-proof.bend as W
import ../bytes/append-proof.bend as Packed

def prev(i: U32) -> U32:
  U32.sub(i, 1)

def before(+i: U32) -> U32:
  prev(U32.max(i, 1))

def down(+i: U32, +p: Nat, +eq: {U32.to_nat(i) == 1n+p : Nat}) -> {U32.to_nat(prev(i)) == p : Nat}:
  +le : N.le(1n, U32.to_nat(i)) = (%Equal.sym(Nat, U32.to_nat(i), 1n+p, eq) : N.le(1n, _); N.zero_le(p))
  Equal.trans(Nat, U32.to_nat(prev(i)), Nat.sub(U32.to_nat(i), 1n), p, L.u32_sub_nat(i, 1, le),
    (%Equal.sym(Nat, U32.to_nat(i), 1n+p, eq) : {Nat.sub(_, 1n) == p : Nat}; N.sub_zero(p)))

def clamp(+i: U32, +p: Nat, +eq: {U32.to_nat(i) == 1n+p : Nat}) -> {before(i) == prev(i) : U32}:
  Equal.cong(U32, U32, prev, U32.max(i, 1), i, L.u32_to_nat_inj(U32.max(i, 1), i,
    Equal.trans(Nat, U32.to_nat(U32.max(i, 1)), Nat.max(U32.to_nat(i), 1n), U32.to_nat(i), L.u32_max_nat(i, 1),
      (%Equal.sym(Nat, U32.to_nat(i), 1n+p, eq) : {Nat.max(_, 1n) == _ : Nat}; Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, 0n), p, N.max_zero(p))))))

def subtract.zero(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), True{}, True{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+ +p:
      match w:
        case WCon{False{}, +t}:
          Equal.cong(Word(p), Word(1n+p), a => WCon{False{}, a}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, subtract.zero(p, t))
        case WCon{True{}, +t}:
          Equal.cong(Word(p), Word(1n+p), a => WCon{True{}, a}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, subtract.zero(p, t))

def octet(+v: U32, +k: Nat) -> U32:
  Bytes.b8(U32.shrn(v, k))

def push(+w: U32, +v: U32, +k: Nat) -> U32:
  U32.or(U32.shln(w, 8n), octet(v, k))

def packed(+w: U32, +v: U32) -> U32:
  push(push(push(push(w, v, 24n), v, 16n), v, 8n), v, 0n)

def keep0(+x: Bool) -> {Bool.or(False{}, Bool.and(x, True{})) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def keep1(+x: Bool) -> {Bool.or(Bool.or(False{}, Bool.and(x, True{})), Bool.and(x, False{})) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def keep2(+x: Bool) -> {Bool.or(Bool.or(Bool.or(False{}, Bool.and(x, True{})), Bool.and(x, False{})), Bool.and(x, False{})) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def keep3(+x: Bool) -> {Bool.or(Bool.or(Bool.or(Bool.or(False{}, Bool.and(x, True{})), Bool.and(x, False{})), Bool.and(x, False{})), Bool.and(x, False{})) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def rebuild(+w: U32, +v: U32) -> {packed(w, v) == v : U32}:
  match w v:
    case U32{WCon{+w0, WCon{+w1, WCon{+w2, WCon{+w3, WCon{+w4, WCon{+w5, WCon{+w6, WCon{+w7, WCon{+w8, WCon{+w9, WCon{+w10, WCon{+w11, WCon{+w12, WCon{+w13, WCon{+w14, WCon{+w15, WCon{+w16, WCon{+w17, WCon{+w18, WCon{+w19, WCon{+w20, WCon{+w21, WCon{+w22, WCon{+w23, WCon{+w24, WCon{+w25, WCon{+w26, WCon{+w27, WCon{+w28, WCon{+w29, WCon{+w30, WCon{+w31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +a : U32 = U32{WCon{w0, WCon{w1, WCon{w2, WCon{w3, WCon{w4, WCon{w5, WCon{w6, WCon{w7, WCon{w8, WCon{w9, WCon{w10, WCon{w11, WCon{w12, WCon{w13, WCon{w14, WCon{w15, WCon{w16, WCon{w17, WCon{w18, WCon{w19, WCon{w20, WCon{w21, WCon{w22, WCon{w23, WCon{w24, WCon{w25, WCon{w26, WCon{w27, WCon{w28, WCon{w29, WCon{w30, WCon{w31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +b : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      W.u32_ext(packed(a, b), b,
        (keep0(v0), (keep0(v1), (keep0(v2), (keep0(v3), (keep0(v4), (keep0(v5), (keep0(v6), (keep0(v7), (keep1(v8), (keep1(v9), (keep1(v10), (keep1(v11), (keep1(v12), (keep1(v13), (keep1(v14), (keep1(v15), (keep2(v16), (keep2(v17), (keep2(v18), (keep2(v19), (keep2(v20), (keep2(v21), (keep2(v22), (keep2(v23), (keep3(v24), (keep3(v25), (keep3(v26), (keep3(v27), (keep3(v28), (keep3(v29), (keep3(v30), (keep3(v31), Unit{})))))))))))))))))))))))))))))))))

def at(x: Bool, y: Bool, t: Word(30n)) -> U32:
  U32{WCon{x, WCon{y, t}}}

def pred3(+t: Word(30n)) -> {prev(at(True{}, True{}, t)) == at(False{}, True{}, t) : U32}:
  Equal.cong(Word(30n), U32, a => at(False{}, True{}, a), Word.adc(30n, t, Word.zero(30n), True{}, True{}), t, subtract.zero(30n, t))

def pred2(+t: Word(30n)) -> {prev(at(False{}, True{}, t)) == at(True{}, False{}, t) : U32}:
  Equal.cong(Word(30n), U32, a => at(True{}, False{}, a), Word.adc(30n, t, Word.zero(30n), True{}, True{}), t, subtract.zero(30n, t))

def pred1(+t: Word(30n)) -> {prev(at(True{}, False{}, t)) == at(False{}, False{}, t) : U32}:
  Equal.cong(Word(30n), U32, a => at(False{}, False{}, a), Word.adc(30n, t, Word.zero(30n), True{}, True{}), t, subtract.zero(30n, t))

def slot(+i: U32) -> U32:
  U32.shrn(i, 2n)

def lane(+i: U32, +k: Nat, +s: U32) -> Type:
  {Bytes.shift(i) == k : Nat} & {slot(i) == s : U32}

def layout(+i: U32) -> Type:
  +s = slot(i)
  +b = prev(i)
  +c = prev(b)
  +d = prev(c)
  lane(i, 24n, s) & lane(b, 16n, s) & lane(c, 8n, s) & lane(d, 0n, s) & {U32.sub(i, 3) == d : U32}

def shift(+x: Bool, +y: Bool, +t: Word(30n)) -> {Bytes.shift(at(x, y, t)) == U32.to_nat(U32.mul(at(x, y, Word.zero(30n)), 8)) : Nat}:
  Equal.cong(U32, Nat, a => U32.to_nat(U32.mul(a, 8)), U32.and(at(x, y, t), 3), at(x, y, Word.zero(30n)), Packed.low2(x, y, t))

def lanes(+t: Word(30n)) -> layout(at(True{}, True{}, t)):
  +i = at(True{}, True{}, t)
  +b = at(False{}, True{}, t)
  +c = at(True{}, False{}, t)
  +d = at(False{}, False{}, t)
  +s = slot(i)
  %Equal.sym(U32, prev(i), b, pred3(t)) :
    lane(i, 24n, s) & lane(_, 16n, s) & lane(prev(_), 8n, s) & lane(prev(prev(_)), 0n, s) & {U32.sub(i, 3) == prev(prev(_)) : U32}
  %Equal.sym(U32, prev(b), c, pred2(t)) :
    lane(i, 24n, s) & lane(b, 16n, s) & lane(_, 8n, s) & lane(prev(_), 0n, s) & {U32.sub(i, 3) == prev(_) : U32}
  %Equal.sym(U32, prev(c), d, pred1(t)) :
    lane(i, 24n, s) & lane(b, 16n, s) & lane(c, 8n, s) & lane(_, 0n, s) & {U32.sub(i, 3) == _ : U32}
  ((shift(True{}, True{}, t), {==}), (shift(False{}, True{}, t), {==}), (shift(True{}, False{}, t), {==}), (shift(False{}, False{}, t), {==}),
    Equal.cong(Word(30n), U32, a => at(False{}, False{}, a), Word.adc(30n, t, Word.zero(30n), True{}, True{}), t, subtract.zero(30n, t)))

def aligned.bits(x: Bool, y: Bool, +t: Word(30n), ok: {U32.is_eq(at(x, y, Word.zero(30n)), 3) == True{} : Bool}) -> layout(at(x, y, t)):
  match x y:
    case True{} True{}:
      lanes(t)
    case False{} True{}:
      Empty.absurd(layout(at(False{}, True{}, t)), W.false_true(ok))
    case True{} False{}:
      Empty.absurd(layout(at(True{}, False{}, t)), W.false_true(ok))
    case False{} False{}:
      Empty.absurd(layout(at(False{}, False{}, t)), W.false_true(ok))

def aligned(i: U32, ok: {U32.is_eq(U32.and(i, 3), 3) == True{} : Bool}) -> layout(i):
  match i:
    case U32{WCon{+x, WCon{+y, +t}}}:
      aligned.bits(x, y, t, (%Packed.low2(x, y, t) : {U32.is_eq(_, 3) == True{} : Bool}; ok))
