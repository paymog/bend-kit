import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bits/field-proof.bend as Field
import ./utf8-spec.bend as Spec

# Six-bit continuation payloads are the radix-64 digits of a code point.
def payload(c: U32) -> U32:
  U32.and(c, 63)

def payload.nat(+c: U32) -> {U32.to_nat(payload(c)) == Nat.mod(U32.to_nat(c), 64n) : Nat}:
  Field.mask_mod(c, 6, {==})

def payload.lt(+c: U32) -> N.lt(U32.to_nat(payload(c)), 64n):
  %Equal.sym(Nat, U32.to_nat(payload(c)), Nat.mod(U32.to_nat(c), 64n), payload.nat(c)) : N.lt(_, 64n)
  N.mod_lt(U32.to_nat(c), 63n)

def mul.bounded(+q: U32, +k: U32, +limit: Nat, e: {limit == L.pow2(32n) : Nat},
    h: N.lt(Nat.mul(U32.to_nat(q), U32.to_nat(k)), limit)) ->
    {U32.to_nat((q * k : U32)) == Nat.mul(U32.to_nat(q), U32.to_nat(k)) : Nat}:
  L.u32_mul_nat(q, k, (%e : N.lt(Nat.mul(U32.to_nat(q), U32.to_nat(k)), _); h))

def step.nat(+q: U32, +r: U32, +limit: Nat, +e: {limit == L.pow2(32n) : Nat},
    +h: N.lt(Nat.add(Nat.mul(U32.to_nat(q), 64n), U32.to_nat(r)), limit)) ->
    {U32.to_nat((q * 64 + r : U32)) == Nat.add(Nat.mul(U32.to_nat(q), 64n), U32.to_nat(r)) : Nat}:
  +p = Nat.mul(U32.to_nat(q), 64n)
  +d = U32.to_nat(r)
  +m = (q * 64 : U32)
  +hp = N.lt_of_le_of_lt(p, Nat.add(p, d), limit, N.le_add_right(p, d), h)
  +em = mul.bounded(q, 64, limit, e, hp)
  +ha : N.lt(Nat.add(U32.to_nat(m), d), limit) = (%Equal.sym(Nat, U32.to_nat(m), p, em) : N.lt(Nat.add(_, d), limit); h)
  %em : {U32.to_nat((m + r : U32)) == Nat.add(_, d) : Nat}
  L.u32_add_nat(m, r, (%e : N.lt(Nat.add(U32.to_nat(m), d), _); ha))

def split.nat(+c: U32) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(c, 6n)), 64n), U32.to_nat(payload(c))) == U32.to_nat(c) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.shrn(c, 6n)), Nat.div(U32.to_nat(c), 64n), Field.shrn_nat(c, 6n)) :
    {Nat.add(Nat.mul(_, 64n), U32.to_nat(payload(c))) == U32.to_nat(c) : Nat}
  %Equal.sym(Nat, U32.to_nat(payload(c)), Nat.mod(U32.to_nat(c), 64n), payload.nat(c)) :
    {Nat.add(Nat.mul(Nat.div(U32.to_nat(c), 64n), 64n), _) == U32.to_nat(c) : Nat}
  N.div_mod_eq(U32.to_nat(c), 63n)

def join.split(+c: U32, +limit: Nat, +e: {limit == L.pow2(32n) : Nat}, h: N.lt(U32.to_nat(c), limit)) ->
    {(U32.shrn(c, 6n) * 64 + payload(c) : U32) == c : U32}:
  +q = U32.shrn(c, 6n)
  +r = payload(c)
  +n = Nat.add(Nat.mul(U32.to_nat(q), 64n), U32.to_nat(r))
  +eq = split.nat(c)
  +bound : N.lt(n, limit) = (%Equal.sym(Nat, n, U32.to_nat(c), eq) : N.lt(_, limit); h)
  L.u32_to_nat_inj((q * 64 + r : U32), c, Equal.trans(Nat, U32.to_nat((q * 64 + r : U32)), n, U32.to_nat(c), step.nat(q, r, limit, e, bound), eq))

def join(+c: U32) -> {(U32.shrn(c, 6n) * 64 + payload(c) : U32) == c : U32}:
  join.split(c, L.pow2(32n), {==}, L.u32_to_nat_lt(c))

def shifted(+c: U32, +s: Nat, +t: Nat) ->
    {U32.shrn(U32.shrn(c, s), t) == U32.shrn(c, Nat.add(s, t)) : U32}:
  +w = Field.word(c)
  %Equal.sym(U32, U32.shrn(c, s), U32{Field.wshr(s, 32n, w)}, Field.shrn_word(s, c)) :
    {U32.shrn(_, t) == U32.shrn(c, Nat.add(s, t)) : U32}
  %Equal.sym(U32, U32.shrn(U32{Field.wshr(s, 32n, w)}, t), U32{Field.wshr(t, 32n, Field.wshr(s, 32n, w))}, Field.shrn_word(t, U32{Field.wshr(s, 32n, w)})) :
    {_ == U32.shrn(c, Nat.add(s, t)) : U32}
  %Equal.sym(Word(32n), Field.wshr(t, 32n, Field.wshr(s, 32n, w)), Field.wshr(Nat.add(t, s), 32n, w), Field.wshr_add(t, s, 32n, w)) :
    {U32{_} == U32.shrn(c, Nat.add(s, t)) : U32}
  %N.add_comm(s, t) : {U32{Field.wshr(_, 32n, w)} == U32.shrn(c, Nat.add(s, t)) : U32}
  Equal.sym(U32, U32.shrn(c, Nat.add(s, t)), U32{Field.wshr(Nat.add(s, t), 32n, w)}, Field.shrn_word(Nat.add(s, t), c))

def add.bounded(+a: U32, +b: U32, +limit: Nat, ep: {limit == L.pow2(32n) : Nat},
    h: N.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit)) ->
    {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  L.u32_add_nat(a, b, (%ep : N.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), _); h))

def digit.bound(+c: U32) -> N.lt(128n+U32.to_nat(payload(c)), 192n):
  N.add_lt_add_left(U32.to_nat(payload(c)), 64n, 128n, payload.lt(c))

def digit.nat.small(+c: U32, +limit: Nat, ep: {limit == L.pow2(32n) : Nat}, fits: N.lt(192n, limit)) ->
    {U32.to_nat(Spec.digit(c, 0n)) == 128n+U32.to_nat(payload(c)) : Nat}:
  add.bounded(128, payload(c), limit, ep, N.lt_trans(128n+U32.to_nat(payload(c)), 192n, limit, digit.bound(c), fits))

def digit.nat(+c: U32) -> {U32.to_nat(Spec.digit(c, 0n)) == 128n+U32.to_nat(payload(c)) : Nat}:
  digit.nat.small(c, L.pow2(32n), {==},
    N.lt_of_le_of_lt(192n, L.pow2(8n), L.pow2(32n), {==}, Field.pow2_lt(8n, 32n, {==})))

def u32.le(+a: U32, +b: U32, h: N.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), L.u32_is_le_nat(a, b)) :
    {_ == True{} : Bool}
  h

def u32.lt(+a: U32, +b: U32, h: N.lt(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), L.u32_is_lt_nat(a, b)) :
    {_ == True{} : Bool}
  h

def le.nat(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> N.le(U32.to_nat(a), U32.to_nat(b)):
  %L.u32_is_le_nat(a, b) : {_ == True{} : Bool}
  h

def lt.nat(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> N.lt(U32.to_nat(a), U32.to_nat(b)):
  %L.u32_is_lt_nat(a, b) : {_ == True{} : Bool}
  h

def le.and(+lo: U32, +b: U32, +hi: U32, l: {U32.is_le(lo, b) == True{} : Bool}, h: {U32.is_le(b, hi) == True{} : Bool}) ->
    {Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(lo, b), True{}, l) : {Bool.and(_, U32.is_le(b, hi)) == True{} : Bool}
  h

def digit.ok(+c: U32) -> {Bool.and(U32.is_le(128, Spec.digit(c, 0n)), U32.is_le(Spec.digit(c, 0n), 191)) == True{} : Bool}:
  +d = Spec.digit(c, 0n)
  +r = U32.to_nat(payload(c))
  +e = digit.nat(c)
  +lo : N.le(128n, U32.to_nat(d)) = (%Equal.sym(Nat, U32.to_nat(d), 128n+r, e) : N.le(128n, _); N.le_add_right(128n, r))
  +hi : N.le(U32.to_nat(d), 191n) = (%Equal.sym(Nat, U32.to_nat(d), 128n+r, e) : N.le(_, 191n); N.le_of_lt_succ(128n+r, 191n, digit.bound(c)))
  le.and(128, d, 191, u32.le(128, d, lo), u32.le(d, 191, hi))

def digit.payload(+c: U32) -> {payload(Spec.digit(c, 0n)) == payload(c) : U32}:
  +b = Spec.digit(c, 0n)
  +r = U32.to_nat(payload(c))
  L.u32_to_nat_inj(payload(b), payload(c),
    (%Equal.sym(Nat, U32.to_nat(payload(b)), Nat.mod(U32.to_nat(b), 64n), payload.nat(b)) : {_ == r : Nat}
     %Equal.sym(Nat, U32.to_nat(b), 128n+r, digit.nat(c)) : {Nat.mod(_, 64n) == r : Nat}
     %N.add_comm(r, 128n) : {Nat.mod(_, 64n) == r : Nat}
     %N.add_mul_mod_self_left_sym(r, 64n, 2n) : {_ == r : Nat}
     N.mod_eq_of_lt(r, 64n, payload.lt(c))))

def append.digit(+c: U32) -> {(U32.shrn(c, 6n) * 64 + payload(Spec.digit(c, 0n)) : U32) == c : U32}:
  %Equal.sym(U32, payload(Spec.digit(c, 0n)), payload(c), digit.payload(c)) : {(U32.shrn(c, 6n) * 64 + _ : U32) == c : U32}
  join(c)

def shift.le.nat(+a: Nat, +b: Nat, +s: Nat, +p: Nat, e: {1n+p == L.pow2(s) : Nat}, h: N.le(a, b)) ->
    N.le(Nat.div(a, L.pow2(s)), Nat.div(b, L.pow2(s))):
  %e : N.le(Nat.div(a, _), Nat.div(b, _))
  N.div_le_div(a, b, p, h)

def shift.le(+a: U32, +b: U32, +s: Nat, +p: Nat, e: {1n+p == L.pow2(s) : Nat}, h: {U32.is_le(a, b) == True{} : Bool}) ->
    {U32.is_le(U32.shrn(a, s), U32.shrn(b, s)) == True{} : Bool}:
  +x = U32.shrn(a, s)
  +y = U32.shrn(b, s)
  u32.le(x, y,
    (%Equal.sym(Nat, U32.to_nat(x), Nat.div(U32.to_nat(a), L.pow2(s)), Field.shrn_nat(a, s)) : N.le(_, U32.to_nat(y))
     %Equal.sym(Nat, U32.to_nat(y), Nat.div(U32.to_nat(b), L.pow2(s)), Field.shrn_nat(b, s)) : N.le(Nat.div(U32.to_nat(a), L.pow2(s)), _)
     shift.le.nat(U32.to_nat(a), U32.to_nat(b), s, p, e, le.nat(a, b, h))))

def shift6.le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) ->
    {U32.is_le(U32.shrn(a, 6n), U32.shrn(b, 6n)) == True{} : Bool}:
  shift.le(a, b, 6n, 63n, {==}, h)

def shift12.le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) ->
    {U32.is_le(U32.shrn(a, 12n), U32.shrn(b, 12n)) == True{} : Bool}:
  %shifted(a, 6n, 6n) : {U32.is_le(_, U32.shrn(b, 12n)) == True{} : Bool}
  %shifted(b, 6n, 6n) : {U32.is_le(U32.shrn(U32.shrn(a, 6n), 6n), _) == True{} : Bool}
  shift6.le(U32.shrn(a, 6n), U32.shrn(b, 6n), shift6.le(a, b, h))

def shift18.le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) ->
    {U32.is_le(U32.shrn(a, 18n), U32.shrn(b, 18n)) == True{} : Bool}:
  %shifted(a, 12n, 6n) : {U32.is_le(_, U32.shrn(b, 18n)) == True{} : Bool}
  %shifted(b, 12n, 6n) : {U32.is_le(U32.shrn(U32.shrn(a, 12n), 6n), _) == True{} : Bool}
  shift6.le(U32.shrn(a, 12n), U32.shrn(b, 12n), shift12.le(a, b, h))

def not.lt(+a: U32, +b: U32, h: {U32.is_le(b, a) == True{} : Bool}) -> {U32.is_lt(a, b) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), L.u32_is_lt_nat(a, b)) : {_ == False{} : Bool}
  N.not_lt_of_le(U32.to_nat(b), U32.to_nat(a), le.nat(b, a, h))

def not.lt.le(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  u32.le(b, a, N.le_of_not_lt(U32.to_nat(a), U32.to_nat(b),
    (%L.u32_is_lt_nat(a, b) : {_ == False{} : Bool}; h)))

def lt.le(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  u32.le(a, b, N.le_of_lt(U32.to_nat(a), U32.to_nat(b), lt.nat(a, b, h)))

def prev.nat(+b: U32, +p: U32, +e: {(b - 1 : U32) == p : U32}, +pos: {U32.is_le(1, b) == True{} : Bool}) ->
    {1n+U32.to_nat(p) == U32.to_nat(b) : Nat}:
  +x = U32.to_nat(b)
  +hp = le.nat(1, b, pos)
  %Equal.cong(U32, Nat, U32.to_nat, (b - 1 : U32), p, e) : {1n+_ == x : Nat}
  %Equal.sym(Nat, U32.to_nat((b - 1 : U32)), Nat.sub(x, 1n), L.u32_sub_nat(b, 1, hp)) : {1n+_ == x : Nat}
  %N.add_comm(Nat.sub(x, 1n), 1n) : {_ == x : Nat}
  N.sub_add_cancel(x, 1n, hp)

def lt.prev(+a: U32, +b: U32, +p: U32, +e: {(b - 1 : U32) == p : U32}, +pos: {U32.is_le(1, b) == True{} : Bool},
    h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, p) == True{} : Bool}:
  u32.le(a, p, N.le_of_lt_succ(U32.to_nat(a), U32.to_nat(p),
    (%Equal.sym(Nat, 1n+U32.to_nat(p), U32.to_nat(b), prev.nat(b, p, e, pos)) : N.lt(U32.to_nat(a), _); lt.nat(a, b, h))))

def le.succ(+a: U32, +b: U32, +p: U32, +e: {(b - 1 : U32) == p : U32}, +pos: {U32.is_le(1, b) == True{} : Bool},
    h: {U32.is_le(a, p) == True{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  u32.lt(a, b,
    (%prev.nat(b, p, e, pos) : N.lt(U32.to_nat(a), _)
     N.lt_succ_of_le(U32.to_nat(a), U32.to_nat(p), le.nat(a, p, h))))

def le.trans(+a: U32, +b: U32, +c: U32,
    p: {U32.is_le(a, b) == True{} : Bool}, q: {U32.is_le(b, c) == True{} : Bool}) ->
    {U32.is_le(a, c) == True{} : Bool}:
  u32.le(a, c, N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), le.nat(a, b, p), le.nat(b, c, q)))

def eq.word(+a: U32, +b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  L.u32_to_nat_inj(a, b, N.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b), (%L.u32_is_eq_nat(a, b) : {_ == True{} : Bool}; e)))

def ne.lt.at(z: Bool, +a: U32, +b: U32, e: {U32.is_eq(a, b) == z : Bool}, h: {U32.is_lt(a, b) == True{} : Bool}) ->
    {U32.is_eq(a, b) == False{} : Bool}:
  match z:
    case True{}:
      +k = eq.word(a, b, e)
      Empty.absurd({U32.is_eq(a, b) == False{} : Bool},
        N.lt_irrefl(U32.to_nat(b))((%k : N.lt(U32.to_nat(_), U32.to_nat(b)); lt.nat(a, b, h))))
    case False{}:
      e

def ne.gt.at(z: Bool, +a: U32, +b: U32, e: {U32.is_eq(a, b) == z : Bool}, h: {U32.is_lt(b, a) == True{} : Bool}) ->
    {U32.is_eq(a, b) == False{} : Bool}:
  match z:
    case True{}:
      +k = eq.word(a, b, e)
      Empty.absurd({U32.is_eq(a, b) == False{} : Bool},
        N.lt_irrefl(U32.to_nat(b))((%k : N.lt(U32.to_nat(b), U32.to_nat(_)); lt.nat(b, a, h))))
    case False{}:
      e

def ne.lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  ne.lt.at(U32.is_eq(a, b), a, b, {==}, h)

def ne.gt(+a: U32, +b: U32, h: {U32.is_lt(b, a) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  ne.gt.at(U32.is_eq(a, b), a, b, {==}, h)

def le.under(+a: U32, +b: U32, +c: U32, p: {U32.is_le(a, b) == True{} : Bool}, q: {U32.is_lt(b, c) == True{} : Bool}) ->
    {U32.is_lt(a, c) == True{} : Bool}:
  u32.lt(a, c, N.lt_of_le_of_lt(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), le.nat(a, b, p), lt.nat(b, c, q)))

def le.over(+a: U32, +b: U32, +c: U32, p: {U32.is_lt(a, b) == True{} : Bool}, q: {U32.is_le(b, c) == True{} : Bool}) ->
    {U32.is_lt(a, c) == True{} : Bool}:
  u32.lt(a, c, N.lt_of_lt_of_le(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), lt.nat(a, b, p), le.nat(b, c, q)))

def tag.nat.bounded(+tag: U32, +x: U32, +upper: U32, +limit: Nat, ep: {limit == L.pow2(32n) : Nat},
    h: {U32.is_le(x, upper) == True{} : Bool}, fits: N.lt(Nat.add(U32.to_nat(tag), U32.to_nat(upper)), limit)) ->
    {U32.to_nat((tag + x : U32)) == Nat.add(U32.to_nat(tag), U32.to_nat(x)) : Nat}:
  +a = U32.to_nat(tag)
  +b = U32.to_nat(x)
  +c = U32.to_nat(upper)
  add.bounded(tag, x, limit, ep, N.lt_of_le_of_lt(Nat.add(a, b), Nat.add(a, c), limit, N.add_le_add_left(b, c, a, le.nat(x, upper, h)), fits))

def tag.nat(+tag: U32, +x: U32, +upper: U32, h: {U32.is_le(x, upper) == True{} : Bool},
    fits: N.le(Nat.add(U32.to_nat(tag), U32.to_nat(upper)), L.pow2(8n))) ->
    {U32.to_nat((tag + x : U32)) == Nat.add(U32.to_nat(tag), U32.to_nat(x)) : Nat}:
  tag.nat.bounded(tag, x, upper, L.pow2(32n), {==}, h,
    N.lt_of_le_of_lt(Nat.add(U32.to_nat(tag), U32.to_nat(upper)), L.pow2(8n), L.pow2(32n), fits, Field.pow2_lt(8n, 32n, {==})))

def tag.le(+tag: U32, +x: U32, +h: U32, +b: U32,
    le: {U32.is_le(x, h) == True{} : Bool}, e: {U32.to_nat(b) == Nat.add(U32.to_nat(tag), U32.to_nat(h)) : Nat},
    add: {U32.to_nat((tag + x : U32)) == Nat.add(U32.to_nat(tag), U32.to_nat(x)) : Nat}) ->
    {U32.is_le((tag + x : U32), b) == True{} : Bool}:
  +k = U32.to_nat(tag)
  u32.le((tag + x : U32), b,
    (%Equal.sym(Nat, U32.to_nat((tag + x : U32)), Nat.add(k, U32.to_nat(x)), add) : N.le(_, U32.to_nat(b))
     %Equal.sym(Nat, U32.to_nat(b), Nat.add(k, U32.to_nat(h)), e) : N.le(Nat.add(k, U32.to_nat(x)), _)
     N.add_le_add_left(U32.to_nat(x), U32.to_nat(h), k, le.nat(x, h, le))))

def le.tag(+tag: U32, +x: U32, +l: U32, +b: U32,
    le: {U32.is_le(l, x) == True{} : Bool}, e: {U32.to_nat(b) == Nat.add(U32.to_nat(tag), U32.to_nat(l)) : Nat},
    add: {U32.to_nat((tag + x : U32)) == Nat.add(U32.to_nat(tag), U32.to_nat(x)) : Nat}) ->
    {U32.is_le(b, (tag + x : U32)) == True{} : Bool}:
  +k = U32.to_nat(tag)
  u32.le(b, (tag + x : U32),
    (%Equal.sym(Nat, U32.to_nat(b), Nat.add(k, U32.to_nat(l)), e) : N.le(_, U32.to_nat((tag + x : U32)))
     %Equal.sym(Nat, U32.to_nat((tag + x : U32)), Nat.add(k, U32.to_nat(x)), add) : N.le(Nat.add(k, U32.to_nat(l)), _)
     N.add_le_add_left(U32.to_nat(l), U32.to_nat(x), k, le.nat(l, x, le))))

def untag(+tag: U32, +q: U32, +b: U32, +digit: U32,
    add: {U32.to_nat((tag + q : U32)) == Nat.add(U32.to_nat(tag), U32.to_nat(q)) : Nat},
    eb: {U32.to_nat(b) == Nat.add(U32.to_nat(tag), U32.to_nat(digit)) : Nat},
    eq: {U32.is_eq((tag + q : U32), b) == True{} : Bool}) -> {q == digit : U32}:
  +t = U32.to_nat(tag)
  +n = U32.to_nat(q)
  +d = U32.to_nat(digit)
  +e : {Nat.add(t, n) == Nat.add(t, d) : Nat} = (
    %add : {_ == Nat.add(t, d) : Nat}
    %eb : {U32.to_nat((tag + q : U32)) == _ : Nat}
    Equal.cong(U32, Nat, U32.to_nat, (tag + q : U32), b, eq.word((tag + q : U32), b, eq)))
  L.u32_to_nat_inj(q, digit,
    (%N.add_sub_cancel_left(t, n) : {_ == d : Nat}
     %Equal.sym(Nat, Nat.add(t, n), Nat.add(t, d), e) : {Nat.sub(_, t) == d : Nat}
     N.add_sub_cancel_left(t, d)))

def tag.payload(+tag: U32, +q: U32, +bits: U32, +factor: Nat, +p: Nat,
    ep: {p == L.pow2(U32.to_nat(bits)) : Nat}, hbits: N.le(U32.to_nat(bits), 32n),
    et: {U32.to_nat(tag) == Nat.mul(p, factor) : Nat}, hq: N.lt(U32.to_nat(q), p),
    add: {U32.to_nat((tag + q : U32)) == Nat.add(U32.to_nat(tag), U32.to_nat(q)) : Nat}) ->
    {U32.and((tag + q : U32), U32.sub(U32.shln(1, U32.to_nat(bits)), 1)) == q : U32}:
  +b = (tag + q : U32)
  +r = U32.to_nat(q)
  +bt = U32.to_nat(bits)
  L.u32_to_nat_inj(U32.and(b, U32.sub(U32.shln(1, bt), 1)), q,
    (%Equal.sym(Nat, U32.to_nat(U32.and(b, U32.sub(U32.shln(1, bt), 1))), Nat.mod(U32.to_nat(b), L.pow2(bt)), Field.mask_mod(b, bits, hbits)) : {_ == r : Nat}
     %ep : {Nat.mod(U32.to_nat(b), _) == r : Nat}
     %Equal.sym(Nat, U32.to_nat(b), Nat.add(U32.to_nat(tag), r), add) : {Nat.mod(_, p) == r : Nat}
     %N.add_comm(r, U32.to_nat(tag)) : {Nat.mod(_, p) == r : Nat}
     %Equal.sym(Nat, U32.to_nat(tag), Nat.mul(p, factor), et) : {Nat.mod(Nat.add(r, _), p) == r : Nat}
     %N.add_mul_mod_self_left_sym(r, p, factor) : {_ == r : Nat}
     N.mod_eq_of_lt(r, p, hq)))

def prefix.split(+x: U32, +q: U32, +m: Nat, e: {U32.shrn(x, 6n) == q : U32}, em: {m == Nat.mul(U32.to_nat(q), 64n) : Nat}) ->
    {Nat.add(m, U32.to_nat(payload(x))) == U32.to_nat(x) : Nat}:
  %Equal.sym(Nat, m, Nat.mul(U32.to_nat(q), 64n), em) : {Nat.add(_, U32.to_nat(payload(x))) == U32.to_nat(x) : Nat}
  %e : {Nat.add(Nat.mul(U32.to_nat(_), 64n), U32.to_nat(payload(x))) == U32.to_nat(x) : Nat}
  split.nat(x)

def prefix.lower(+x: U32, +m: Nat, +d: U32, +lo: U32,
    ex: {Nat.add(m, U32.to_nat(payload(x))) == U32.to_nat(x) : Nat},
    el: {Nat.add(m, U32.to_nat(d)) == U32.to_nat(lo) : Nat},
    h: {U32.is_le(lo, x) == True{} : Bool}) -> {U32.is_le(d, payload(x)) == True{} : Bool}:
  +t = U32.to_nat(d)
  +r = U32.to_nat(payload(x))
  u32.le(d, payload(x),
    (%N.add_le_add_iff_left_sym(m, t, r) : {_ == True{} : Bool}
     %Equal.sym(Nat, Nat.add(m, t), U32.to_nat(lo), el) : N.le(_, Nat.add(m, r))
     %Equal.sym(Nat, Nat.add(m, r), U32.to_nat(x), ex) : N.le(U32.to_nat(lo), _)
     le.nat(lo, x, h)))

def prefix.upper(+x: U32, +m: Nat, +d: U32, +hi: U32,
    ex: {Nat.add(m, U32.to_nat(payload(x))) == U32.to_nat(x) : Nat},
    eh: {Nat.add(m, U32.to_nat(d)) == U32.to_nat(hi) : Nat},
    h: {U32.is_le(x, hi) == True{} : Bool}) -> {U32.is_le(payload(x), d) == True{} : Bool}:
  +t = U32.to_nat(d)
  +r = U32.to_nat(payload(x))
  u32.le(payload(x), d,
    (%N.add_le_add_iff_left_sym(m, r, t) : {_ == True{} : Bool}
     %Equal.sym(Nat, Nat.add(m, r), U32.to_nat(x), ex) : N.le(_, Nat.add(m, t))
     %Equal.sym(Nat, Nat.add(m, t), U32.to_nat(hi), eh) : N.le(U32.to_nat(x), _)
     le.nat(x, hi, h)))

def le.antisym(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}, k: {U32.is_le(b, a) == True{} : Bool}) -> {a == b : U32}:
  L.u32_to_nat_inj(a, b, N.le_antisymm(U32.to_nat(a), U32.to_nat(b), le.nat(a, b, h), le.nat(b, a, k)))

def le.zero(+a: U32) -> {U32.is_le(0, a) == True{} : Bool}:
  u32.le(0, a, N.zero_le(U32.to_nat(a)))

def tail.le(+b: U32) -> {U32.is_le(payload(b), 63) == True{} : Bool}:
  u32.le(payload(b), 63, N.le_of_lt_succ(U32.to_nat(payload(b)), 63n, payload.lt(b)))

def tail.range(+b: U32, l: {U32.is_le(128, b) == True{} : Bool}, h: {U32.is_le(b, 191) == True{} : Bool}) ->
    {U32.shrn(b, 6n) == 2 : U32}:
  le.antisym(U32.shrn(b, 6n), 2, shift6.le(b, 191, h), shift6.le(128, b, l))

def tail.lower(+b: U32, +d: U32, +lo: U32, hb: {U32.shrn(b, 6n) == 2 : U32},
    el: {128n+U32.to_nat(d) == U32.to_nat(lo) : Nat}, h: {U32.is_le(lo, b) == True{} : Bool}) ->
    {U32.is_le(d, payload(b)) == True{} : Bool}:
  prefix.lower(b, 128n, d, lo, prefix.split(b, 2, 128n, hb, {==}), el, h)

def tail.upper(+b: U32, +d: U32, +hi: U32, hb: {U32.shrn(b, 6n) == 2 : U32},
    eh: {128n+U32.to_nat(d) == U32.to_nat(hi) : Nat}, h: {U32.is_le(b, hi) == True{} : Bool}) ->
    {U32.is_le(payload(b), d) == True{} : Bool}:
  prefix.upper(b, 128n, d, hi, prefix.split(b, 2, 128n, hb, {==}), eh, h)

def push(+q: U32, +b: U32) -> U32:
  (q * 64 + payload(b) : U32)

def push.sum(+q: U32, +b: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(q), 64n), U32.to_nat(payload(b)))

def push.bounds.nat(+q: U32, +b: U32, +v: U32,
    +hq: N.le(U32.to_nat(q), U32.to_nat(U32.shrn(v, 6n))),
    +hb: N.le(U32.to_nat(payload(b)), U32.to_nat(payload(v)))) ->
    N.le(push.sum(q, b), U32.to_nat(v)):
  +x = U32.to_nat(q)
  +y = U32.to_nat(U32.shrn(v, 6n))
  %split.nat(v) : N.le(push.sum(q, b), _)
  N.add_le_add(Nat.mul(x, 64n), U32.to_nat(payload(b)), Nat.mul(y, 64n), U32.to_nat(payload(v)), N.mul_le_mul_right(x, y, 64n, hq), hb)

def push.bounds(+q: U32, +b: U32, +v: U32,
    hq: {U32.is_le(q, U32.shrn(v, 6n)) == True{} : Bool},
    hb: {U32.is_le(payload(b), payload(v)) == True{} : Bool}) ->
    N.le(push.sum(q, b), U32.to_nat(v)):
  push.bounds.nat(q, b, v, le.nat(q, U32.shrn(v, 6n), hq), le.nat(payload(b), payload(v), hb))

def push.exact.cap(+q: U32, +b: U32, +v: U32, +cap: Nat, ep: {cap == L.pow2(32n) : Nat},
    h: N.le(push.sum(q, b), U32.to_nat(v)), vcap: N.lt(U32.to_nat(v), cap)) ->
    {U32.to_nat(push(q, b)) == push.sum(q, b) : Nat}:
  step.nat(q, payload(b), cap, ep, N.lt_of_le_of_lt(push.sum(q, b), U32.to_nat(v), cap, h, vcap))

def push.exact(+q: U32, +b: U32, +v: U32, h: N.le(push.sum(q, b), U32.to_nat(v))) ->
    {U32.to_nat(push(q, b)) == push.sum(q, b) : Nat}:
  push.exact.cap(q, b, v, L.pow2(32n), {==}, h, L.u32_to_nat_lt(v))

def push.upper(+q: U32, +b: U32, +v: U32, +h: N.le(push.sum(q, b), U32.to_nat(v))) ->
    {U32.is_le(push(q, b), v) == True{} : Bool}:
  u32.le(push(q, b), v,
    (%Equal.sym(Nat, U32.to_nat(push(q, b)), push.sum(q, b), push.exact(q, b, v, h)) : N.le(_, U32.to_nat(v)); h))

def push.lower(+q: U32, +b: U32, +v: U32,
    hq: {U32.is_le(U32.shrn(v, 6n), q) == True{} : Bool},
    hb: {U32.is_le(payload(v), payload(b)) == True{} : Bool},
    exact: {U32.to_nat(push(q, b)) == push.sum(q, b) : Nat}) ->
    {U32.is_le(v, push(q, b)) == True{} : Bool}:
  +x = U32.to_nat(U32.shrn(v, 6n))
  +y = U32.to_nat(q)
  u32.le(v, push(q, b),
    (%Equal.sym(Nat, U32.to_nat(push(q, b)), push.sum(q, b), exact) : N.le(U32.to_nat(v), _)
     %split.nat(v) : N.le(_, push.sum(q, b))
     N.add_le_add(Nat.mul(x, 64n), U32.to_nat(payload(v)), Nat.mul(y, 64n), U32.to_nat(payload(b)),
       N.mul_le_mul_right(x, y, 64n, le.nat(U32.shrn(v, 6n), q, hq)), le.nat(payload(v), payload(b), hb))))
