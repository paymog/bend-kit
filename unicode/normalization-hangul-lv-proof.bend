import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./normalization-fixed-proof.bend as F
import ./normalization-pair-proof.bend as P
import ./normalization-constants-proof.bend as W
import ./normalization-syllable-count-proof.bend as Count
import ./normalization-jamo-proof.bend as J
import ./normalization-hangul-proof.bend as H
import ./normalization-hangul-arithmetic-proof.bend as A
import ./normalization-hangul-layout-proof.bend as Layout

def size_eq(+l: Nat, +v: Nat, +t: Nat, +rows: Nat, +cols: Nat, +total: Nat, a: {Nat.mul(l, v) == rows : Nat}, b: {Nat.mul(v, t) == cols : Nat},
    c: {Nat.mul(l, cols) == total : Nat}) -> {Nat.mul(rows, t) == total : Nat}:
  %a : {Nat.mul(_, t) == total : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.mul(l, v), t), Nat.mul(l, Nat.mul(v, t)), N.mul_assoc(l, v, t)) : {_ == total : Nat}
  %Equal.sym(Nat, Nat.mul(v, t), cols, b) : {Nat.mul(l, _) == total : Nat}
  c

def size() -> {Nat.mul(399n, U32.to_nat(28)) == U32.to_nat(11172) : Nat}:
  size_eq(19n, 21n, U32.to_nat(28), 399n, U32.to_nat(588), U32.to_nat(11172), {==}, {==}, Count.exact())

def cap() -> N.lt(Nat.add(U32.to_nat(44032), U32.to_nat(11172)), L.pow2(32n)):
  H.sum_safe(44032, U32.to_nat(11172), 55204, W.add(44032, 11172, 55204, {==}, {==}))

def syllable(+s: U32, +small: N.lt(U32.to_nat(s), U32.to_nat(11172))) -> {U.decomp(U32.add(44032, s)) == U.hangul.dec(s) : String}:
  +v = U32.add(44032, s)
  +b = U32.sub(v, 44032)
  %Equal.sym(U32, b, s, A.open_sum(44032, s, U32.to_nat(11172), N.le_of_lt(U32.to_nat(s), U32.to_nat(11172), small), cap())) :
    {U.decomp.if(U32.is_lt(_, 11172), _, v) == U.hangul.dec(s) : String}
  %Equal.sym(Bool, U32.is_lt(s, 11172), True{}, J.lt_word(s, 11172, small)) : {U.decomp.if(_, s, v) == U.hangul.dec(s) : String}
  {==}

def decompose(+s: U32, +l: U32, +v: U32, +t: U32, +q: U32, t_ok: N.lt(U32.to_nat(t), 28n),
    q_at: {U32.to_nat(q) == Nat.add(Nat.mul(U32.to_nat(l), 21n), U32.to_nat(v)) : Nat},
    s_at: {U32.to_nat(s) == Nat.add(Nat.mul(U32.to_nat(q), 28n), U32.to_nat(t)) : Nat},
    rest: {U32.to_nat(U32.add(U32.mul(v, 28), t)) == Nat.add(Nat.mul(U32.to_nat(v), 28n), U32.to_nat(t)) : Nat} & N.lt(U32.to_nat(U32.add(U32.mul(v, 28), t)), U32.to_nat(588))) ->
    {U.hangul.dec(s) == Layout.bytes(l, v, t) : String}:
  (eq, bound) = rest
  Layout.use_remainder(s, l, v, t, q, U32.add(U32.mul(v, 28), t), t_ok, q_at, s_at, eq, bound)

def known_layout(+s: U32, +l: U32, +v: U32, +t: U32, +q: U32, +v_ok: N.lt(U32.to_nat(v), 21n), +t_ok: N.lt(U32.to_nat(t), 28n),
    q_at: {U32.to_nat(q) == Nat.add(Nat.mul(U32.to_nat(l), 21n), U32.to_nat(v)) : Nat},
    s_at: {U32.to_nat(s) == Nat.add(Nat.mul(U32.to_nat(q), 28n), U32.to_nat(t)) : Nat}) -> {U.hangul.dec(s) == Layout.bytes(l, v, t) : String}:
  decompose(s, l, v, t, q, t_ok, q_at, s_at, Layout.digit_pair(v, t, 28, 21n, 588, {==}, v_ok, t_ok))

def l_point(+l: U32, h: N.lt(U32.to_nat(l), 19n)) -> {U.decomp(U32.add(4352, l)) == F.one(U32.add(4352, l)) : String}:
  H.scalar(4352, l, 19n, 4371, W.add(4352, 19, 4371, {==}, {==}), {==}, {==}, h, N.le_of_lt(Nat.add(U32.to_nat(44032), U32.to_nat(11172)), L.pow2(32n), cap()))

def v_point(+v: U32, h: N.lt(U32.to_nat(v), 21n)) -> {U.decomp(U32.add(4449, v)) == F.one(U32.add(4449, v)) : String}:
  H.scalar(4449, v, 21n, 4470, W.add(4449, 21, 4470, {==}, {==}), {==}, {==}, h, N.le_of_lt(Nat.add(U32.to_nat(44032), U32.to_nat(11172)), L.pow2(32n), cap()))

def product_fits(+q: U32, +count: Nat, +m: U32, +cap: U32, e: {Nat.mul(count, U32.to_nat(m)) == U32.to_nat(cap) : Nat},
    bound: N.lt(U32.to_nat(q), count), pos: N.lt(0n, U32.to_nat(m))) -> N.lt(Nat.mul(U32.to_nat(q), U32.to_nat(m)), U32.to_nat(cap)):
  +d = U32.to_nat(m)
  +p = Nat.mul(U32.to_nat(q), d)
  %e : N.lt(p, _)
  %N.add_zero(p) : N.lt(_, Nat.mul(count, d))
  A.group(U32.to_nat(q), count, d, 0n, bound, pos)

def close(+a: U32, +b: U32, +l: U32, +v: U32, +q: U32, +a_id: {U32.add(4352, l) == a : U32}, +b_id: {U32.add(4449, v) == b : U32},
    +l_ok: N.lt(U32.to_nat(l), 19n), +v_ok: N.lt(U32.to_nat(v), 21n),
    rung: {U32.to_nat(q) == Nat.add(Nat.mul(U32.to_nat(l), 21n), U32.to_nat(v)) : Nat} & N.lt(U32.to_nat(q), 399n)) ->
    P.Verified(a, b, Some{U32.add(44032, U32.mul(q, 28))}):
  (row, +q_ok) = rung
  +s = U32.mul(q, 28)
  +prod = Nat.mul(U32.to_nat(q), U32.to_nat(28))
  +s_eq = Layout.multiply_small(q, 28, 399n, 11172, size(), q_ok)
  +sf : N.lt(U32.to_nat(s), U32.to_nat(11172)) = (
    %Equal.sym(Nat, U32.to_nat(s), prod, s_eq) : N.lt(_, U32.to_nat(11172))
    product_fits(q, 399n, 28, 11172, size(), q_ok, {==}))
  +exact : {U32.to_nat(s) == Nat.add(prod, 0n) : Nat} = Equal.trans(Nat, U32.to_nat(s), prod, Nat.add(prod, 0n), s_eq, Equal.sym(Nat, Nat.add(prod, 0n), prod, N.add_zero(prod)))
  +left = U.decomp(U32.add(44032, s))
  %Equal.sym(String, left, U.hangul.dec(s), syllable(s, sf)) : {_ == String.append(U.decomp(a), U.decomp(b)) : String}
  %Equal.sym(String, U.hangul.dec(s), Layout.bytes(l, v, 0), known_layout(s, l, v, 0, q, v_ok, {==}, row, exact)) : {_ == String.append(U.decomp(a), U.decomp(b)) : String}
  %a_id : {Layout.bytes(l, v, 0) == String.append(U.decomp(_), U.decomp(b)) : String}
  %b_id : {Layout.bytes(l, v, 0) == String.append(U.decomp(U32.add(4352, l)), U.decomp(_)) : String}
  %Equal.sym(String, U.decomp(U32.add(4352, l)), F.one(U32.add(4352, l)), l_point(l, l_ok)) : {Layout.bytes(l, v, 0) == String.append(_, U.decomp(U32.add(4449, v))) : String}
  %Equal.sym(String, U.decomp(U32.add(4449, v)), F.one(U32.add(4449, v)), v_point(v, v_ok)) : {Layout.bytes(l, v, 0) == String.append(F.one(U32.add(4352, l)), _) : String}
  {==}

def assemble(+a: U32, +b: U32, +l: U32, +v: U32,
    la: {U32.add(4352, l) == a : U32} & N.lt(U32.to_nat(l), 19n), vb: {U32.add(4449, v) == b : U32} & N.lt(U32.to_nat(v), 21n)) ->
    P.Verified(a, b, Some{U32.add(44032, U32.mul(U32.add(U32.mul(l, 21), v), 28))}):
  (a_id, +a_ok) = la
  (b_id, +b_ok) = vb
  close(a, b, l, v, U32.add(U32.mul(l, 21), v), a_id, b_id, a_ok, b_ok, Layout.digit_pair(l, v, 21, 19n, 399, {==}, a_ok, b_ok))

def lv(+a: U32, +b: U32, left: {U32.is_lt(U32.sub(a, 4352), 19) == True{} : Bool}, right: {U32.is_lt(U32.sub(b, 4449), 21) == True{} : Bool}) ->
    P.Verified(a, b, U.hangul.lv(True{}, a, b)):
  assemble(a, b, U32.sub(a, 4352), U32.sub(b, 4449),
    A.fits(4352, a, 19, H.sum_safe(4352, 19n, 4371, W.add(4352, 19, 4371, {==}, {==})), left),
    A.fits(4449, b, 21, H.sum_safe(4449, 21n, 4470, W.add(4449, 21, 4470, {==}, {==})), right))
