import Base
import ./regex.bend as R
import ../bytes/canonical-model.bend as B
import ../bits/field-proof.bend as W
import ../encoding/utf8-arithmetic-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Fits(m: Maybe<&2, U32>, +n: Nat) -> Data:
  match m:
    case None{}:
      Unit
    case Some{w}:
      N.le(n, U32.to_nat(w))

def sum.room(+p: Nat, +q: Nat, +c: Nat, +k: Nat, +limit: Nat, power: {c == L.pow2(k) : Nat},
    room: N.lt(L.pow2(1n+k), limit), lp: N.le(p, c), lq: N.le(q, c)) ->
    N.lt(Nat.add(p, q), limit):
  +both = N.add_le_add(p, q, c, c, lp, lq)
  N.lt_of_le_of_lt(Nat.add(p, q), Nat.add(c, c), limit, both,
    (%Equal.sym(Nat, c, L.pow2(k), power) : N.lt(Nat.add(_, _), limit); %N.double_eq_add(L.pow2(k)) : N.lt(_, limit); room))

def add.picked(keep: Bool, +cap: U32, +k: Nat, +limit: Nat, lim: {limit == L.pow2(32n) : Nat},
    power: {U32.to_nat(cap) == L.pow2(k) : Nat},
    room: N.lt(L.pow2(1n+k), limit), +a: U32, +b: U32, +x: Nat, +y: Nat,
    hx: Fits(Some{a}, x), hy: Fits(Some{b}, y),
    test: {(U32.is_le(a, cap) && U32.is_le(b, cap)) && U32.is_le((a + b : U32), cap) == keep : Bool}) ->
    Fits(Bool.pick(Maybe<&2, U32>, keep, Some{(a + b : U32)}, None{}), Nat.add(x, y)):
  match keep:
    case False{}:
      Unit{}
    case True{}:
      +p = U32.to_nat(a)
      +q = U32.to_nat(b)
      +c = U32.to_nat(cap)
      +ok = U32.is_le(a, cap)
      +next = U32.is_le(b, cap)
      +last = U32.is_le((a + b : U32), cap)
      +both = B.and_left(ok && next, last, test)
      +sum = A.add.bounded(a, b, limit, lim, sum.room(p, q, c, k, limit, power, room,
        A.le.nat(a, cap, B.and_left(ok, next, both)),
        A.le.nat(b, cap, B.and_right(ok, next, both))))
      %Equal.sym(Nat, U32.to_nat((a + b : U32)), Nat.add(p, q), sum) : N.le(Nat.add(x, y), _)
      N.add_le_add(x, y, p, q, hx, hy)

def cap.power(+cap: U32, +k: Nat, word: {cap == U32.shln(1, k) : U32}, small: N.lt(k, 32n)) ->
    {U32.to_nat(cap) == L.pow2(k) : Nat}:
  %Equal.sym(U32, cap, U32.shln(1, k), word) : {U32.to_nat(_) == L.pow2(k) : Nat}
  W.shln_one_nat(k, small)

def add(a: Maybe<&2, U32>, b: Maybe<&2, U32>, +x: Nat, +y: Nat, hx: Fits(a, x), hy: Fits(b, y)) ->
    Fits(R.mx.add(a, b), Nat.add(x, y)):
  match a b:
    case Some{+p} Some{+q}:
      +c = R.lt.cap()
      add.picked((U32.is_le(p, c) && U32.is_le(q, c)) && U32.is_le((p + q : U32), c),
        c, 20n, L.pow2(32n), {==}, cap.power(c, 20n, {==}, {==}), W.pow2_lt(21n, 32n, {==}), p, q, x, y, hx, hy, {==})
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}

def max.picked(small: Bool, side: Bool, +a: U32, +b: U32, +n: Nat,
    h: Fits(Bool.pick(Maybe<&2, U32>, side, Some{a}, Some{b}), n), test: {U32.is_lt(a, b) == small : Bool}) ->
    Fits(Some{Bool.pick(U32, small, b, a)}, n):
  match small side:
    case True{} True{}:
      N.le_trans(n, U32.to_nat(a), U32.to_nat(b), h, N.le_of_lt(U32.to_nat(a), U32.to_nat(b), A.lt.nat(a, b, test)))
    case True{} False{}:
      h
    case False{} True{}:
      h
    case False{} False{}:
      N.le_trans(n, U32.to_nat(b), U32.to_nat(a), h, A.le.nat(b, a, A.not.lt.le(a, b, test)))

def max(side: Bool, a: Maybe<&2, U32>, b: Maybe<&2, U32>, +n: Nat, h: Fits(Bool.pick(Maybe<&2, U32>, side, a, b), n)) ->
    Fits(R.mx.max(a, b), n):
  match side a b:
    case +left Some{+p} Some{+q}:
      max.picked(U32.is_lt(p, q), left, p, q, n, h, {==})
    case _ None{} _:
      Unit{}
    case _ Some{_} None{}:
      Unit{}

def zero(m: Maybe<&2, U32>) -> Fits(m, 0n):
  match m:
    case None{}:
      Unit{}
    case Some{+a}:
      N.zero_le(U32.to_nat(a))

def plus.single(keep: Bool, +a: U32, +x: Nat, h: Fits(Some{a}, x), eq: {U32.is_eq(a, 0) == keep : Bool}) ->
    Fits(Bool.pick(Maybe<&2, U32>, keep, Some{0}, None{}), x):
  match keep:
    case False{}:
      Unit{}
    case True{}:
      %A.eq.word(a, 0, eq) : Fits(Some{_}, x)
      h

def plus.once(m: Maybe<&2, U32>, +x: Nat, h: Fits(m, x)) -> Fits(R.lt.pmax(m), x):
  match m:
    case None{}:
      Unit{}
    case Some{+a}:
      plus.single(U32.is_eq(a, 0), a, x, h, {==})

def plus.both(keep: Bool, +x: Nat, +y: Nat,
    hx: Fits(Bool.pick(Maybe<&2, U32>, keep, Some{0}, None{}), x),
    hy: Fits(Bool.pick(Maybe<&2, U32>, keep, Some{0}, None{}), y)) ->
    Fits(Bool.pick(Maybe<&2, U32>, keep, Some{0}, None{}), Nat.add(x, y)):
  match keep:
    case False{}:
      Unit{}
    case True{}:
      N.add_le_add(x, y, 0n, 0n, hx, hy)

def plus.join(m: Maybe<&2, U32>, +x: Nat, +y: Nat, hx: Fits(R.lt.pmax(m), x), hy: Fits(R.lt.pmax(m), y)) ->
    Fits(R.lt.pmax(m), Nat.add(x, y)):
  match m:
    case None{}:
      Unit{}
    case Some{+a}:
      plus.both(U32.is_eq(a, 0), x, y, hx, hy)
