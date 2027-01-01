import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./normalization-fixed-proof.bend as F
import ./normalization-pair-proof.bend as P
import ./normalization-constants-proof.bend as W
import ./normalization-jamo-proof.bend as J
import ./normalization-blocking-proof.bend as B
import ./normalization-hangul-proof.bend as H
import ./normalization-hangul-arithmetic-proof.bend as A
import ./normalization-hangul-layout-proof.bend as Layout
import ./normalization-hangul-lv-proof.bend as LV

def extend(+base: U32, +s: U32, +t: U32, +p: U32, +cap: Nat,
    +bound: N.lt(Nat.add(U32.to_nat(base), cap), L.pow2(32n)), s_in: N.le(U32.to_nat(s), cap), p_in: N.le(U32.to_nat(p), cap),
    +eq: {U32.to_nat(p) == Nat.add(U32.to_nat(s), U32.to_nat(t)) : Nat}) ->
    {U32.add(U32.add(base, s), t) == U32.add(base, p) : U32}:
  +a = U32.add(base, s)
  +b = U32.to_nat(base)
  +x = U32.to_nat(s)
  +y = U32.to_nat(t)
  +z = U32.to_nat(p)
  +bo = U32.to_nat(a)
  +old = Nat.add(b, x)
  +next = Nat.add(b, z)
  +before = L.u32_add_nat(base, s, A.add_room(base, s, cap, s_in, bound))
  +room = A.add_room(base, p, cap, p_in, bound)
  +sums : {Nat.add(bo, y) == next : Nat} = (
    %Equal.sym(Nat, bo, old, before) : {Nat.add(_, y) == next : Nat}
    %Equal.sym(Nat, z, Nat.add(x, y), eq) : {Nat.add(old, y) == Nat.add(b, _) : Nat}
    N.add_assoc(b, x, y))
  +fits : N.lt(Nat.add(bo, y), L.pow2(32n)) = (%Equal.sym(Nat, Nat.add(bo, y), next, sums) : N.lt(_, L.pow2(32n)); room)
  +r = U32.add(a, t)
  +w = U32.add(base, p)
  L.u32_to_nat_inj(r, w, Equal.trans(Nat, U32.to_nat(r), Nat.add(bo, y), U32.to_nat(w), L.u32_add_nat(a, t, fits),
    Equal.trans(Nat, Nat.add(bo, y), next, U32.to_nat(w), sums, Equal.sym(Nat, U32.to_nat(w), next, L.u32_add_nat(base, p, room)))))

def t_point(+t: U32, h: N.lt(U32.to_nat(t), 28n)) -> {U.decomp(U32.add(4519, t)) == F.one(U32.add(4519, t)) : String}:
  H.scalar(4519, t, 28n, 4547, W.add(4519, 28, 4547, {==}, {==}), {==}, {==}, h, N.le_of_lt(Nat.add(U32.to_nat(44032), U32.to_nat(11172)), L.pow2(32n), LV.cap()))

def extra(+l: U32, +v: U32, +t: U32, +pos: N.lt(0n, U32.to_nat(t))) -> {Layout.bytes(l, v, t) == String.append(Layout.bytes(l, v, 0), F.one(U32.add(4519, t))) : String}:
  +no : {U32.is_eq(t, 0) == False{} : Bool} = (
    %Equal.sym(Bool, U32.is_eq(t, 0), U32.is_le(t, 0), L.u32_eq0_le(t)) : {_ == False{} : Bool}
    %Equal.sym(Bool, U32.is_le(t, 0), Nat.is_le(U32.to_nat(t), 0n), L.u32_is_le_nat(t, 0)) : {_ == False{} : Bool}
    B.no_le(Nat.is_le(U32.to_nat(t), 0n), U32.to_nat(t), 0n, {==}, pos))
  +last = F.one(U32.add(4519, t))
  %Equal.sym(Bool, U32.is_eq(t, 0), False{}, no) :
    {SCon{Chr{U32.add(4352, l)}, SCon{Chr{U32.add(4449, v)}, Bool.pick(String, _, "", last)}} == String.append(Layout.bytes(l, v, 0), last) : String}
  {==}

def packed(+s: U32, e: {U32.mod(s, 28) == 0 : U32}, facts: H.DivMod(s, 28)) ->
    {U32.to_nat(s) == Nat.add(Nat.mul(U32.to_nat(U32.div(s, 28)), 28n), 0n) : Nat}:
  (whole, remainder) = facts
  %e : {U32.to_nat(s) == Nat.add(Nat.mul(U32.to_nat(U32.div(s, 28)), 28n), U32.to_nat(_)) : Nat}
  Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(U32.div(s, 28)), 28n), U32.to_nat(U32.mod(s, 28))), U32.to_nat(s), whole)

def prove(+a: U32, +b: U32, +s: U32, +t: U32, +q: U32, +l: U32, +v: U32, +p: U32,
    +orig: {U32.add(44032, s) == a : U32}, +trail: {U32.add(4519, t) == b : U32},
    +s_ok: N.lt(U32.to_nat(s), U32.to_nat(11172)), +t_ok: N.lt(U32.to_nat(t), 28n), +v_ok: N.lt(U32.to_nat(v), 21n),
    pos: N.lt(0n, U32.to_nat(t)), +old: {U32.to_nat(s) == Nat.add(Nat.mul(U32.to_nat(q), 28n), 0n) : Nat},
    +row: {U32.to_nat(q) == Nat.add(Nat.mul(U32.to_nat(l), 21n), U32.to_nat(v)) : Nat},
    next: {U32.to_nat(p) == Nat.add(Nat.mul(U32.to_nat(q), U32.to_nat(28)), U32.to_nat(t)) : Nat} & N.lt(U32.to_nat(p), U32.to_nat(11172))) ->
    P.Verified(a, b, Some{U32.add(a, t)}):
  (+p_at, +p_ok) = next
  +product = Nat.mul(U32.to_nat(q), U32.to_nat(28))
  +s_at : {U32.to_nat(s) == product : Nat} = Equal.trans(Nat, U32.to_nat(s), Nat.add(product, 0n), product, old, N.add_zero(product))
  +s_add : {U32.to_nat(p) == Nat.add(U32.to_nat(s), U32.to_nat(t)) : Nat} = (%Equal.sym(Nat, U32.to_nat(s), product, s_at) : {U32.to_nat(p) == Nat.add(_, U32.to_nat(t)) : Nat}; p_at)
  +added : {U32.add(U32.add(44032, s), t) == U32.add(44032, p) : U32} = extend(44032, s, t, p, U32.to_nat(11172), LV.cap(),
    N.le_of_lt(U32.to_nat(s), U32.to_nat(11172), s_ok), N.le_of_lt(U32.to_nat(p), U32.to_nat(11172), p_ok), s_add)
  %orig : {U.decomp(U32.add(_, t)) == String.append(U.decomp(_), U.decomp(b)) : String}
  %trail : {U.decomp(U32.add(U32.add(44032, s), t)) == String.append(U.decomp(U32.add(44032, s)), U.decomp(_)) : String}
  %Equal.sym(U32, U32.add(U32.add(44032, s), t), U32.add(44032, p), added) : {U.decomp(_) == String.append(U.decomp(U32.add(44032, s)), U.decomp(U32.add(4519, t))) : String}
  %Equal.sym(String, U.decomp(U32.add(44032, p)), U.hangul.dec(p), LV.syllable(p, p_ok)) : {_ == String.append(U.decomp(U32.add(44032, s)), U.decomp(U32.add(4519, t))) : String}
  %Equal.sym(String, U.decomp(U32.add(44032, s)), U.hangul.dec(s), LV.syllable(s, s_ok)) : {U.hangul.dec(p) == String.append(_, U.decomp(U32.add(4519, t))) : String}
  %Equal.sym(String, U.decomp(U32.add(4519, t)), F.one(U32.add(4519, t)), t_point(t, t_ok)) : {U.hangul.dec(p) == String.append(U.hangul.dec(s), _) : String}
  %Equal.sym(String, U.hangul.dec(p), Layout.bytes(l, v, t), LV.known_layout(p, l, v, t, q, v_ok, t_ok, row, p_at)) : {_ == String.append(U.hangul.dec(s), F.one(U32.add(4519, t))) : String}
  %Equal.sym(String, U.hangul.dec(s), Layout.bytes(l, v, 0), LV.known_layout(s, l, v, 0, q, v_ok, {==}, row, old)) : {Layout.bytes(l, v, t) == String.append(_, F.one(U32.add(4519, t))) : String}
  extra(l, v, t, pos)

def rows(+a: U32, +b: U32, +s: U32, +t: U32, +q: U32,
    orig: {U32.add(44032, s) == a : U32} & N.lt(U32.to_nat(s), U32.to_nat(11172)),
    trail: {U32.add(4519, t) == b : U32} & N.lt(U32.to_nat(t), 28n), pos: N.lt(0n, U32.to_nat(t)),
    +q_ok: N.lt(U32.to_nat(q), 399n), old: {U32.to_nat(s) == Nat.add(Nat.mul(U32.to_nat(q), 28n), 0n) : Nat}, layout: H.DivMod(q, 21)) ->
    P.Verified(a, b, Some{U32.add(a, t)}):
  (a_eq, a_ok) = orig
  (b_eq, +b_ok) = trail
  (q_at, v_ok) = layout
  +p = U32.add(U32.mul(q, 28), t)
  prove(a, b, s, t, q, U32.div(q, 21), U32.mod(q, 21), p, a_eq, b_eq, a_ok, b_ok, v_ok, pos, old,
    Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(U32.div(q, 21)), 21n), U32.to_nat(U32.mod(q, 21))), U32.to_nat(q), q_at),
    Layout.digit_pair(q, t, 28, 399n, 11172, LV.size(), q_ok, b_ok))

def lvt(+a: U32, +b: U32, +s_ok: {U32.is_lt(U32.sub(a, 44032), 11172) == True{} : Bool},
    r: {U32.mod(U32.sub(a, 44032), 28) == 0 : U32}, pos: {U32.is_lt(0, U32.sub(b, 4519)) == True{} : Bool}, t_ok: {U32.is_lt(U32.sub(b, 4519), 28) == True{} : Bool}) ->
    P.Verified(a, b, U.hangul.lvt(True{}, a, U32.sub(b, 4519))):
  +s = U32.sub(a, 44032)
  +t = U32.sub(b, 4519)
  +q = U32.div(s, 28)
  rows(a, b, s, t, q, A.fits(44032, a, 11172, LV.cap(), s_ok),
    A.fits(4519, b, 28, H.sum_safe(4519, 28n, 4547, W.add(4519, 28, 4547, {==}, {==})), t_ok), J.lt(0, t, pos),
    H.div_bound(s, 28, 399n, U32.to_nat(11172), LV.size(), J.lt(s, 11172, s_ok), L.u32_divmod_nat(s, 28, {==})),
    packed(s, r, L.u32_divmod_nat(s, 28, {==})), L.u32_divmod_nat(q, 21, {==}))
