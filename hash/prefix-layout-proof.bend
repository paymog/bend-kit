import Base
import ./prefix-fold-proof.bend as P
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../archive/crc-layout-proof.bend as CRC
import bend-mathlib@0.8.0.0/nat.bend as N

def split(+w: U32, +k: U32, +p: Nat, e: {L.pow2(U32.to_nat(k)) == 1n+p : Nat}, h: N.le(U32.to_nat(k), 32n)) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(w, U32.to_nat(k))), 1n+p), U32.to_nat(U32.and(w, Bits.mask(k)))) == U32.to_nat(w) : Nat}:
  +x = U32.to_nat(w)
  +m = L.pow2(U32.to_nat(k))
  +u = U32.to_nat(U32.shrn(w, U32.to_nat(k)))
  +v = U32.to_nat(U32.and(w, Bits.mask(k)))
  %Equal.sym(Nat, u, Nat.div(x, m), F.shrn_nat(w, U32.to_nat(k))) : {Nat.add(Nat.mul(_, 1n+p), v) == x : Nat}
  %Equal.sym(Nat, v, Nat.mod(x, m), F.mask_mod(w, k, h)) : {Nat.add(Nat.mul(Nat.div(x, m), 1n+p), _) == x : Nat}
  %Equal.sym(Nat, m, 1n+p, e) : {Nat.add(Nat.mul(Nat.div(x, _), 1n+p), Nat.mod(x, _)) == x : Nat}
  N.div_mod_eq(x, p)

def left(+a: Nat, +b: Nat, +total: Nat, e: {Nat.add(a, b) == total : Nat}) -> N.le(a, total):
  %e : N.le(a, _)
  N.le_add_right(a, b)

def scaled(+w: U32, +k: U32, +p: Nat, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +pow: {L.pow2(U32.to_nat(k)) == 1n+p : Nat}, bits: N.le(U32.to_nat(k), 32n), fit: N.lt(U32.to_nat(w), lim)) ->
    {U32.to_nat(U32.shln(U32.shrn(w, U32.to_nat(k)), U32.to_nat(k))) == Nat.mul(U32.to_nat(U32.shrn(w, U32.to_nat(k))), 1n+p) : Nat}:
  +q = U32.shrn(w, U32.to_nat(k))
  +m = Nat.mul(U32.to_nat(q), 1n+p)
  +eq = split(w, k, p, pow, bits)
  +cap = left(m, U32.to_nat(U32.and(w, Bits.mask(k))), U32.to_nat(w), eq)
  +ok = N.lt_of_le_of_lt(m, U32.to_nat(w), L.pow2(32n), cap, N.lt_of_lt_of_le(U32.to_nat(w), lim, L.pow2(32n), fit, hu))
  +k0 = U32.to_nat(k)
  +p0 = L.pow2(k0)
  +ok0 : N.lt(Nat.mul(U32.to_nat(q), p0), L.pow2(32n)) =
    (%Equal.sym(Nat, p0, 1n+p, pow) : N.lt(Nat.mul(U32.to_nat(q), _), L.pow2(32n)); ok)
  Equal.trans(Nat, U32.to_nat(U32.shln(q, k0)), Nat.mul(U32.to_nat(q), p0), m,
    CRC.shift_bound(k0, q, L.pow2(32n), {==}, ok0),
    Equal.cong(Nat, Nat, x => Nat.mul(U32.to_nat(q), x), p0, 1n+p, pow))

def shr_and(+w: U32, +k: U32, +src: U32, +dst: U32, e: {U32.to_nat(src) == Nat.add(U32.to_nat(k), U32.to_nat(dst)) : Nat}) ->
    {U32.shrn(U32.and(w, Bits.mask(src)), U32.to_nat(k)) == U32.and(U32.shrn(w, U32.to_nat(k)), Bits.mask(dst)) : U32}:
  +j = U32.to_nat(k)
  +s = U32.to_nat(src)
  +d = U32.to_nat(dst)
  +a = F.word(w)
  +v : U32 = U32{F.low(32n, s, a)}
  +u : U32 = U32{F.wshr(j, 32n, a)}
  %Equal.sym(U32, U32.and(w, Bits.mask(src)), v, F.and_mask_word(w, src)) : {U32.shrn(_, j) == U32.and(U32.shrn(w, j), Bits.mask(dst)) : U32}
  %Equal.sym(U32, U32.shrn(v, j), U32{F.wshr(j, 32n, F.low(32n, s, a))}, F.shrn_word(j, v)) : {_ == U32.and(U32.shrn(w, j), Bits.mask(dst)) : U32}
  %Equal.sym(U32, U32.shrn(w, j), u, F.shrn_word(j, w)) : {U32{F.wshr(j, 32n, F.low(32n, s, a))} == U32.and(_, Bits.mask(dst)) : U32}
  %Equal.sym(U32, U32.and(u, Bits.mask(dst)), U32{F.low(32n, d, F.wshr(j, 32n, a))}, F.and_mask_word(u, dst)) : {U32{F.wshr(j, 32n, F.low(32n, s, a))} == _ : U32}
  %Equal.sym(Nat, s, Nat.add(j, d), e) : {U32{F.wshr(j, 32n, F.low(32n, _, a))} == U32{F.low(32n, d, F.wshr(j, 32n, a))} : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, F.wshr(j, 32n, F.low(32n, Nat.add(j, d), a)), F.low(32n, d, F.wshr(j, 32n, a)),
    Equal.sym(Word(32n), F.low(32n, d, F.wshr(j, 32n, a)), F.wshr(j, 32n, F.low(32n, Nat.add(j, d), a)), F.low_wshr(j, 32n, d, a)))

def tail(+n: U32) -> {Nat.add(Nat.mul(P.q(n), 4n), U32.to_nat(U32.and(n, 3))) == U32.to_nat(n) : Nat}:
  split(n, 2, 3n, {==}, {==})

def floor2(+w: U32) -> U32:
  U32.shln(U32.shrn(w, 1n), 1n)

def floor4(+w: U32) -> U32:
  U32.shln(U32.shrn(w, 2n), 2n)

def floor8(+w: U32) -> U32:
  U32.shln(U32.shrn(w, 3n), 3n)

def from_zero(+n: U32, +m: Nat, +size: U32, h: N.le(Nat.mul(m, U32.to_nat(size)), P.q(n))) -> P.Range(n, 0, m, size):
  %Equal.sym(Nat, Nat.add(Nat.mul(m, U32.to_nat(size)), 0n), Nat.mul(m, U32.to_nat(size)), N.add_zero(Nat.mul(m, U32.to_nat(size)))) :
    N.le(_, P.q(n))
  h

def from_split(+n: U32, +start: U32, +count: Nat, +size: U32, +stop: Nat, h: N.le(stop, P.q(n)),
    e: {Nat.add(U32.to_nat(start), Nat.mul(count, U32.to_nat(size))) == stop : Nat}) -> P.Range(n, start, count, size):
  %N.add_comm(U32.to_nat(start), Nat.mul(count, U32.to_nat(size))) : N.le(_, P.q(n))
  %Equal.sym(Nat, Nat.add(U32.to_nat(start), Nat.mul(count, U32.to_nat(size))), stop, e) : N.le(_, P.q(n))
  h

def bound32(+n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    P.Range(n, 0, U32.to_nat(floor4(U32.shrn(n, 2n))), 1) &
    P.Range(n, floor4(U32.shrn(n, 2n)), U32.to_nat(U32.shrn(U32.and(n, 15), 2n)), 1):
  +w = U32.shrn(n, 2n)
  +start = floor4(w)
  +a = U32.to_nat(start)
  +b = U32.to_nat(U32.and(w, 3))
  +c = U32.to_nat(U32.shrn(U32.and(n, 15), 2n))
  +m = Nat.mul(U32.to_nat(U32.shrn(w, 2n)), 4n)
  +es = scaled(w, 2, 3n, lim, hu, {==}, {==}, P.strict(n, lim, fit))
  +part : {Nat.add(a, b) == P.q(n) : Nat} = (%Equal.sym(Nat, a, m, es) : {Nat.add(_, b) == P.q(n) : Nat}; split(w, 2, 3n, {==}, {==}))
  +eb = Equal.cong(U32, Nat, U32.to_nat, U32.shrn(U32.and(n, 15), 2n), U32.and(w, 3), shr_and(n, 2, 4, 2, {==}))
  +tail0 = Equal.trans(Nat, Nat.add(a, Nat.mul(c, 1n)), Nat.add(a, c), Nat.add(a, b),
    Equal.cong(Nat, Nat, v => Nat.add(a, v), Nat.mul(c, 1n), c, N.mul_one(c)), Equal.cong(Nat, Nat, v => Nat.add(a, v), c, b, eb))
  +first : N.le(Nat.mul(a, 1n), P.q(n)) =
    (%Equal.sym(Nat, Nat.mul(a, 1n), a, N.mul_one(a)) : N.le(_, P.q(n)); left(a, b, P.q(n), part))
  (from_zero(n, a, 1, first), from_split(n, start, c, 1, P.q(n), N.le_refl(P.q(n)),
    Equal.trans(Nat, Nat.add(a, Nat.mul(c, 1n)), Nat.add(a, b), P.q(n), tail0, part)))

def even(+n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {Nat.add(U32.to_nat(floor2(U32.shrn(n, 2n))), U32.to_nat(U32.and(U32.shrn(n, 2n), 1))) == P.q(n) : Nat}:
  +w = U32.shrn(n, 2n)
  +a = U32.to_nat(floor2(w))
  +b = U32.to_nat(U32.and(w, 1))
  +s = Nat.mul(U32.to_nat(U32.shrn(w, 1n)), 2n)
  %Equal.sym(Nat, a, s, scaled(w, 1, 1n, lim, hu, {==}, {==}, P.strict(n, lim, fit))) : {Nat.add(_, b) == P.q(n) : Nat}
  split(w, 1, 1n, {==}, {==})

def twice(+n: U32) -> N.le(Nat.mul(U32.to_nat(U32.shrn(n, 3n)), 2n), P.q(n)):
  +w = U32.shrn(n, 2n)
  left(Nat.mul(U32.to_nat(U32.shrn(n, 3n)), 2n), U32.to_nat(U32.and(w, 1)), P.q(n), split(w, 1, 1n, {==}, {==}))

def scale_split(+a: Nat, +b: Nat, +c: Nat, e: {Nat.add(a, b) == c : Nat}, +s: Nat) ->
    {Nat.add(Nat.mul(a, s), Nat.mul(b, s)) == Nat.mul(c, s) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.mul(a, s), Nat.mul(b, s)), Nat.mul(Nat.add(a, b), s), Nat.mul(c, s),
    Equal.sym(Nat, Nat.mul(Nat.add(a, b), s), Nat.add(Nat.mul(a, s), Nat.mul(b, s)), N.add_mul(a, b, s)),
    Equal.cong(Nat, Nat, x => Nat.mul(x, s), Nat.add(a, b), c, e))

def paired(+n: U32, +m: U32, +start: U32, +c: U32, split0: {Nat.add(U32.to_nat(m), U32.to_nat(c)) == U32.to_nat(U32.shrn(n, 3n)) : Nat},
    e: {U32.to_nat(start) == Nat.mul(U32.to_nat(m), 2n) : Nat}) -> P.Range(n, start, U32.to_nat(c), 2):
  +a = U32.to_nat(m)
  +b = U32.to_nat(c)
  +total = U32.to_nat(U32.shrn(n, 3n))
  +bounds : {Nat.add(U32.to_nat(start), Nat.mul(b, 2n)) == Nat.mul(total, 2n) : Nat} =
    (%Equal.sym(Nat, U32.to_nat(start), Nat.mul(a, 2n), e) : {Nat.add(_, Nat.mul(b, 2n)) == Nat.mul(total, 2n) : Nat}; scale_split(a, b, total, split0, 2n))
  from_split(n, start, b, 2, Nat.mul(total, 2n), twice(n), bounds)

def q3_lt(+n: U32, +lim: Nat, fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) -> N.lt(U32.to_nat(U32.shrn(n, 3n)), lim):
  %Equal.sym(Nat, U32.to_nat(U32.shrn(n, 3n)), Nat.div(U32.to_nat(n), L.pow2(3n)), F.shrn_nat(n, 3n)) : N.lt(_, lim)
  N.lt_of_le_of_lt(Nat.div(U32.to_nat(n), L.pow2(3n)), Nat.add(U32.to_nat(n), 3n), lim,
    N.le_trans(Nat.div(U32.to_nat(n), L.pow2(3n)), U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), N.div_le_self(U32.to_nat(n), L.pow2(3n)), N.le_add_right(U32.to_nat(n), 3n)), fit)

def double_product(+a: Nat, +b: Nat, +p: Nat, e: {Nat.mul(b, 2n) == p : Nat}) -> {Nat.mul(a, p) == Nat.mul(Nat.mul(a, b), 2n) : Nat}:
  %e : {Nat.mul(a, _) == Nat.mul(Nat.mul(a, b), 2n) : Nat}
  Equal.sym(Nat, Nat.mul(Nat.mul(a, b), 2n), Nat.mul(a, Nat.mul(b, 2n)), N.mul_assoc(a, b, 2n))

def xx64_bounds(+n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    P.Range(n, 0, U32.to_nat(U32.shln(U32.shrn(n, 5n), 2n)), 2) &
    P.Range(n, U32.shln(U32.shrn(n, 5n), 3n), U32.to_nat(U32.shrn(U32.and(n, 31), 3n)), 2):
  +w = U32.shrn(n, 2n)
  +v = U32.shrn(n, 3n)
  +q = U32.to_nat(U32.shrn(n, 5n))
  +m = floor4(v)
  +a = U32.to_nat(m)
  +j = floor8(w)
  +d = U32.shrn(U32.and(n, 31), 3n)
  +e4 = scaled(v, 2, 3n, lim, hu, {==}, {==}, q3_lt(n, lim, fit))
  +e8 = scaled(w, 3, 7n, lim, hu, {==}, {==}, P.strict(n, lim, fit))
  +ends : {U32.to_nat(j) == Nat.mul(a, 2n) : Nat} =
    (%Equal.sym(Nat, U32.to_nat(j), Nat.mul(q, 8n), e8) : {_ == Nat.mul(a, 2n) : Nat}
     %Equal.sym(Nat, a, Nat.mul(q, 4n), e4) : {Nat.mul(q, 8n) == Nat.mul(_, 2n) : Nat}
     double_product(q, 4n, 8n, {==}))
  +whole : N.le(Nat.mul(a, 2n), P.q(n)) = (
    %ends : N.le(_, P.q(n))
    %Equal.sym(Nat, U32.to_nat(j), Nat.mul(q, 8n), e8) : N.le(_, P.q(n))
    left(Nat.mul(q, 8n), U32.to_nat(U32.and(w, 7)), P.q(n), split(w, 3, 7n, {==}, {==})))
  +erem = shr_and(n, 3, 5, 2, {==})
  +part : {Nat.add(a, U32.to_nat(d)) == U32.to_nat(v) : Nat} =
    (%Equal.sym(U32, d, U32.and(v, 3), erem) : {Nat.add(a, U32.to_nat(_)) == U32.to_nat(v) : Nat}
     %Equal.sym(Nat, a, Nat.mul(q, 4n), e4) : {Nat.add(_, U32.to_nat(U32.and(v, 3))) == U32.to_nat(v) : Nat}
     split(v, 2, 3n, {==}, {==}))
  (from_zero(n, a, 2, whole), paired(n, m, j, d, part, ends))

def crc_bounds(+n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    P.Range(n, 0, U32.to_nat(U32.shrn(n, 4n)), 4) &
    P.Range(n, U32.shln(U32.shrn(n, 4n), 2n), U32.to_nat(U32.and(U32.shrn(n, 3n), 1)), 2) &
    P.Range(n, U32.shln(U32.shrn(n, 3n), 1n), U32.to_nat(U32.and(U32.shrn(n, 2n), 1)), 1):
  +w = U32.shrn(n, 2n)
  +v = U32.shrn(n, 3n)
  +q = U32.to_nat(U32.shrn(n, 4n))
  +i = floor2(v)
  +a = U32.to_nat(i)
  +j = floor4(w)
  +k = floor2(w)
  +b = U32.to_nat(U32.and(w, 1))
  +e2 = scaled(v, 1, 1n, lim, hu, {==}, {==}, q3_lt(n, lim, fit))
  +e4 = scaled(w, 2, 3n, lim, hu, {==}, {==}, P.strict(n, lim, fit))
  +ends : {U32.to_nat(j) == Nat.mul(a, 2n) : Nat} =
    (%Equal.sym(Nat, U32.to_nat(j), Nat.mul(q, 4n), e4) : {_ == Nat.mul(a, 2n) : Nat}
     %Equal.sym(Nat, a, Nat.mul(q, 2n), e2) : {Nat.mul(q, 4n) == Nat.mul(_, 2n) : Nat}
     double_product(q, 2n, 4n, {==}))
  +part : {Nat.add(a, U32.to_nat(U32.and(v, 1))) == U32.to_nat(v) : Nat} =
    (%Equal.sym(Nat, a, Nat.mul(q, 2n), e2) : {Nat.add(_, U32.to_nat(U32.and(v, 1))) == U32.to_nat(v) : Nat}
     split(v, 1, 1n, {==}, {==}))
  +fin : {Nat.add(U32.to_nat(k), Nat.mul(b, 1n)) == P.q(n) : Nat} =
    (%Equal.sym(Nat, Nat.mul(b, 1n), b, N.mul_one(b)) : {Nat.add(U32.to_nat(k), _) == P.q(n) : Nat}; even(n, lim, hu, fit))
  (from_zero(n, q, 4, left(Nat.mul(q, 4n), U32.to_nat(U32.and(w, 3)), P.q(n), split(w, 2, 3n, {==}, {==}))),
    paired(n, i, j, U32.and(v, 1), part, ends), from_split(n, k, b, 1, P.q(n), N.le_refl(P.q(n)), fin))
