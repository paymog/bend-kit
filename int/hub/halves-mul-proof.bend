# Generated from int/halves-mul-proof.bend by python3 scripts/gen-int-hub-proof.py.
import Base
import bend-kit-int@0.3.0.0/int.bend as New
import ./halves-proof.bend as H
import ./halves-shift-proof.bend as Shift
import ../school-proof.bend as School
import ../../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# W64.mul against Word.mul. m is the digit base 2^16 as a U32 and base says
# that m * m is 2^32.
# Moves an upper bound across an equation without a conversion check.
def lt_to(-a: Nat, -b: Nat, -c: Nat, e: {b == c : Nat}, h: N.lt(a, b)) -> N.lt(a, c):
  %e : N.lt(a, _)
  h

def parts(+x: U32, +m: U32, +hm: N.lt(0n, U32.to_nat(m))) ->
  {Nat.add(Nat.mul(U32.to_nat(U32.div(x, m)), U32.to_nat(m)), U32.to_nat(U32.mod(x, m))) == U32.to_nat(x) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.div(x, m)), Nat.div(U32.to_nat(x), U32.to_nat(m)), L.u32_div_nat(x, m, hm)) :
    {Nat.add(Nat.mul(_, U32.to_nat(m)), U32.to_nat(U32.mod(x, m))) == U32.to_nat(x) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.mod(x, m)), Nat.mod(U32.to_nat(x), U32.to_nat(m)), L.u32_mod_nat(x, m, hm)) :
    {Nat.add(Nat.mul(Nat.div(U32.to_nat(x), U32.to_nat(m)), U32.to_nat(m)), _) == U32.to_nat(x) : Nat}
  School.split(U32.to_nat(x), U32.to_nat(m))

def digit_mod(+x: U32, +m: U32, +hm: N.lt(0n, U32.to_nat(m))) -> N.lt(U32.to_nat(U32.mod(x, m)), U32.to_nat(m)):
  L.lt_rw(U32.to_nat(U32.mod(x, m)), Nat.mod(U32.to_nat(x), U32.to_nat(m)), U32.to_nat(m), L.u32_mod_nat(x, m, hm), School.mod_small(U32.to_nat(x), U32.to_nat(m), hm))

def digit_div(+x: U32, +m: U32, +hm: N.lt(0n, U32.to_nat(m)), base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) -> N.lt(U32.to_nat(U32.div(x, m)), U32.to_nat(m)):
  L.lt_rw(U32.to_nat(U32.div(x, m)), Nat.div(U32.to_nat(x), U32.to_nat(m)), U32.to_nat(m), L.u32_div_nat(x, m, hm),
    School.quotient_small(U32.to_nat(x), U32.to_nat(m),
      lt_to(U32.to_nat(x), L.pow2(32n), Nat.mul(U32.to_nat(m), U32.to_nat(m)),
        Equal.sym(Nat, Nat.mul(U32.to_nat(m), U32.to_nat(m)), L.pow2(32n), base), L.u32_to_nat_lt(x))))

def mac_mul(+x: U32, +y: U32, +c: U32, h: N.lt(Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(c)), L.pow2(32n))) ->
  {U32.to_nat(U32.mul(x, y)) == Nat.mul(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  L.u32_mul_nat(x, y, N.lt_of_le_of_lt(Nat.mul(U32.to_nat(x), U32.to_nat(y)), Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(c)), L.pow2(32n),
    N.le_add_right(Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(c)), h))

def mac_fit(+x: U32, +y: U32, +c: U32, +h: N.lt(Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(c)), L.pow2(32n))) ->
  {U32.to_nat(U32.add(U32.mul(x, y), c)) == Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(c)) : Nat}:
  %mac_mul(x, y, c, h) : {U32.to_nat(U32.add(U32.mul(x, y), c)) == Nat.add(_, U32.to_nat(c)) : Nat}
  L.u32_add_nat(U32.mul(x, y), c,
    (%Equal.sym(Nat, U32.to_nat(U32.mul(x, y)), Nat.mul(U32.to_nat(x), U32.to_nat(y)), mac_mul(x, y, c, h)) : N.lt(Nat.add(_, U32.to_nat(c)), L.pow2(32n))
      h))

# x*y + c for digits x, y and c does not wrap.
def mac(+m: U32, +x: U32, +y: U32, +c: U32, hx: N.lt(U32.to_nat(x), U32.to_nat(m)), hy: N.lt(U32.to_nat(y), U32.to_nat(m)), hc: N.lt(U32.to_nat(c), U32.to_nat(m)),
  base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) ->
  {U32.to_nat(U32.add(U32.mul(x, y), c)) == Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(c)) : Nat}:
  mac_fit(x, y, c, lt_to(Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(c)), Nat.mul(U32.to_nat(m), U32.to_nat(m)), L.pow2(32n), base,
    School.digits_fit(U32.to_nat(m), U32.to_nat(x), U32.to_nat(y), U32.to_nat(c), hx, hy, hc)))

# Residues modulo p = 2^32 add up.
def residue(+x: U32) -> {U32.to_nat(x) == Nat.mod(U32.to_nat(x), L.pow2(32n)) : Nat}:
  Equal.sym(Nat, Nat.mod(U32.to_nat(x), L.pow2(32n)), U32.to_nat(x), N.mod_eq_of_lt(U32.to_nat(x), L.pow2(32n), L.u32_to_nat_lt(x)))

def mod_sum(+p: Nat, +a: Nat, +b: Nat, +x: Nat, +y: Nat, ex: {x == Nat.mod(a, p) : Nat}, ey: {y == Nat.mod(b, p) : Nat}) ->
  {Nat.mod(Nat.add(x, y), p) == Nat.mod(Nat.add(a, b), p) : Nat}:
  %Equal.sym(Nat, x, Nat.mod(a, p), ex) : {Nat.mod(Nat.add(_, y), p) == Nat.mod(Nat.add(a, b), p) : Nat}
  %Equal.sym(Nat, y, Nat.mod(b, p), ey) : {Nat.mod(Nat.add(Nat.mod(a, p), _), p) == Nat.mod(Nat.add(a, b), p) : Nat}
  Equal.trans(Nat, Nat.mod(Nat.add(Nat.mod(a, p), Nat.mod(b, p)), p), Nat.mod(Nat.add(Nat.mod(a, p), b), p), Nat.mod(Nat.add(a, b), p),
    L.mod_add_right(Nat.mod(a, p), b, p), L.mod_add_left(a, b, p))

def residue_add(+x: U32, +y: U32, +a: Nat, +b: Nat, ex: {U32.to_nat(x) == Nat.mod(a, L.pow2(32n)) : Nat}, ey: {U32.to_nat(y) == Nat.mod(b, L.pow2(32n)) : Nat}) ->
  {U32.to_nat(U32.add(x, y)) == Nat.mod(Nat.add(a, b), L.pow2(32n)) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.add(x, y)), Nat.mod(Nat.add(U32.to_nat(x), U32.to_nat(y)), L.pow2(32n)), Nat.mod(Nat.add(a, b), L.pow2(32n)),
    L.u32_add_mod(x, y), mod_sum(L.pow2(32n), a, b, U32.to_nat(x), U32.to_nat(y), ex, ey))

# The high half: hi is h modulo 2^32, where h * 2^32 + lo is the exact product.
def High(+hi: U32, +h: Nat, +a: Nat, +b: Nat, +low: Nat, +mm: Nat) -> Type:
  {U32.to_nat(hi) == Nat.mod(h, L.pow2(32n)) : Nat} & {Nat.mul(a, b) == Nat.add(Nat.mul(h, mm), low) : Nat} & N.lt(low, mm)

def top_u(+m: U32, +x1: U32, +x0: U32, +y0: U32) -> U32:
  U32.add(U32.mul(x1, y0), U32.div(U32.mul(x0, y0), m))

def top_v(+m: U32, +x1: U32, +x0: U32, +y1: U32, +y0: U32) -> U32:
  U32.add(U32.mul(x0, y1), U32.mod(top_u(m, x1, x0, y0), m))

def top_h(+m: U32, +x1: U32, +x0: U32, +y1: U32, +y0: U32) -> Nat:
  Nat.add(Nat.add(Nat.mul(U32.to_nat(x1), U32.to_nat(y1)), U32.to_nat(U32.div(top_u(m, x1, x0, y0), m))), U32.to_nat(U32.div(top_v(m, x1, x0, y1, y0), m)))

def top_low(+m: U32, +x1: U32, +x0: U32, +y1: U32, +y0: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(U32.mod(top_v(m, x1, x0, y1, y0), m)), U32.to_nat(m)), U32.to_nat(U32.mod(U32.mul(x0, y0), m)))

def zero_digit(+m: U32, hm: N.lt(0n, U32.to_nat(m))) -> N.lt(U32.to_nat(0), U32.to_nat(m)):
  hm

def mul_digits(+m: U32, +x: U32, +y: U32, hx: N.lt(U32.to_nat(x), U32.to_nat(m)), hy: N.lt(U32.to_nat(y), U32.to_nat(m)), hm: N.lt(0n, U32.to_nat(m)),
  base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) -> {U32.to_nat(U32.mul(x, y)) == Nat.mul(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  mac_mul(x, y, 0, lt_to(Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(0)), Nat.mul(U32.to_nat(m), U32.to_nat(m)), L.pow2(32n), base,
    School.digits_fit(U32.to_nat(m), U32.to_nat(x), U32.to_nat(y), U32.to_nat(0), hx, hy, hm)))

def low_fits(+m: Nat, +r: Nat, +z: Nat, hr: N.lt(r, m), hz: N.lt(z, m)) -> N.lt(Nat.add(Nat.mul(r, m), z), Nat.mul(m, m)):
  N.lt_of_lt_of_le(Nat.add(Nat.mul(r, m), z), Nat.add(Nat.mul(r, m), m), Nat.mul(m, m),
    N.add_lt_add_left(z, m, Nat.mul(r, m), hz),
    (%N.succ_mul(r, m) : N.le(_, Nat.mul(m, m))
      N.mul_le_mul_right(1n+r, m, m, N.succ_le_of_lt(r, m, hr))))

def top_hi(+m: U32, +x1: U32, +y1: U32, +u: U32, +w: U32) -> U32:
  U32.add(U32.add(U32.mul(x1, y1), U32.div(u, m)), U32.div(w, m))

def high_residue(+a: U32, +q1: U32, +q2: U32, +n: Nat, ea: {U32.to_nat(a) == Nat.mod(n, L.pow2(32n)) : Nat}) ->
  {U32.to_nat(U32.add(U32.add(a, q1), q2)) == Nat.mod(Nat.add(Nat.add(n, U32.to_nat(q1)), U32.to_nat(q2)), L.pow2(32n)) : Nat}:
  residue_add(U32.add(a, q1), q2, Nat.add(n, U32.to_nat(q1)), U32.to_nat(q2),
    residue_add(a, q1, n, U32.to_nat(q1), ea, residue(q1)), residue(q2))

# The digit-wise divisions of one column: x*y + c = q*m + r.
def column(+m: U32, +x: U32, +y: U32, +c: U32, +hm: N.lt(0n, U32.to_nat(m)), hx: N.lt(U32.to_nat(x), U32.to_nat(m)), hy: N.lt(U32.to_nat(y), U32.to_nat(m)),
  hc: N.lt(U32.to_nat(c), U32.to_nat(m)), base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) ->
  {Nat.add(Nat.mul(U32.to_nat(U32.div(U32.add(U32.mul(x, y), c), m)), U32.to_nat(m)), U32.to_nat(U32.mod(U32.add(U32.mul(x, y), c), m))) ==
    Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(c)) : Nat}:
  %mac(m, x, y, c, hx, hy, hc, base) :
    {Nat.add(Nat.mul(U32.to_nat(U32.div(U32.add(U32.mul(x, y), c), m)), U32.to_nat(m)), U32.to_nat(U32.mod(U32.add(U32.mul(x, y), c), m))) == _ : Nat}
  parts(U32.add(U32.mul(x, y), c), m, hm)

def column0(+m: U32, +x: U32, +y: U32, +hm: N.lt(0n, U32.to_nat(m)), hx: N.lt(U32.to_nat(x), U32.to_nat(m)), hy: N.lt(U32.to_nat(y), U32.to_nat(m)),
  base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) ->
  {Nat.add(Nat.mul(U32.to_nat(U32.div(U32.mul(x, y), m)), U32.to_nat(m)), U32.to_nat(U32.mod(U32.mul(x, y), m))) == Nat.mul(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  %mul_digits(m, x, y, hx, hy, hm, base) :
    {Nat.add(Nat.mul(U32.to_nat(U32.div(U32.mul(x, y), m)), U32.to_nat(m)), U32.to_nat(U32.mod(U32.mul(x, y), m))) == _ : Nat}
  parts(U32.mul(x, y), m, hm)

def high_exact(+m: U32, +x1: U32, +x0: U32, +y1: U32, +y0: U32, +hm: N.lt(0n, U32.to_nat(m)), +base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat},
  +h1: N.lt(U32.to_nat(x1), U32.to_nat(m)), +h0: N.lt(U32.to_nat(x0), U32.to_nat(m)), +g1: N.lt(U32.to_nat(y1), U32.to_nat(m)), +g0: N.lt(U32.to_nat(y0), U32.to_nat(m))) ->
  {Nat.mul(Nat.add(Nat.mul(U32.to_nat(x1), U32.to_nat(m)), U32.to_nat(x0)), Nat.add(Nat.mul(U32.to_nat(y1), U32.to_nat(m)), U32.to_nat(y0))) ==
    Nat.add(Nat.mul(top_h(m, x1, x0, y1, y0), Nat.mul(U32.to_nat(m), U32.to_nat(m))), top_low(m, x1, x0, y1, y0)) : Nat}:
  School.school(U32.to_nat(m), U32.to_nat(x1), U32.to_nat(x0), U32.to_nat(y1), U32.to_nat(y0), U32.to_nat(U32.div(U32.mul(x0, y0), m)), U32.to_nat(U32.mod(U32.mul(x0, y0), m)),
    U32.to_nat(U32.div(top_u(m, x1, x0, y0), m)), U32.to_nat(U32.mod(top_u(m, x1, x0, y0), m)), U32.to_nat(U32.div(top_v(m, x1, x0, y1, y0), m)), U32.to_nat(U32.mod(top_v(m, x1, x0, y1, y0), m)),
    column0(m, x0, y0, hm, h0, g0, base),
    column(m, x1, y0, U32.div(U32.mul(x0, y0), m), hm, h1, g0, digit_div(U32.mul(x0, y0), m, hm, base), base),
    column(m, x0, y1, U32.mod(top_u(m, x1, x0, y0), m), hm, h0, g1, digit_mod(top_u(m, x1, x0, y0), m, hm), base))

def high_low(+m: U32, +x1: U32, +x0: U32, +y1: U32, +y0: U32, +hm: N.lt(0n, U32.to_nat(m)), +base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat},
  +h1: N.lt(U32.to_nat(x1), U32.to_nat(m)), +h0: N.lt(U32.to_nat(x0), U32.to_nat(m)), +g1: N.lt(U32.to_nat(y1), U32.to_nat(m)), +g0: N.lt(U32.to_nat(y0), U32.to_nat(m))) -> N.lt(top_low(m, x1, x0, y1, y0), Nat.mul(U32.to_nat(m), U32.to_nat(m))):
  low_fits(U32.to_nat(m), U32.to_nat(U32.mod(top_v(m, x1, x0, y1, y0), m)), U32.to_nat(U32.mod(U32.mul(x0, y0), m)), digit_mod(top_v(m, x1, x0, y1, y0), m, hm), digit_mod(U32.mul(x0, y0), m, hm))

def exact_lo(+a: Nat, +b: Nat, +h: Nat, +low: Nat, +mm: Nat, +p: Nat, +lo: Nat, +em: {mm == p : Nat}, +e: {Nat.mul(a, b) == Nat.add(Nat.mul(h, mm), low) : Nat},
  hl: N.lt(low, mm), elo: {lo == Nat.mod(Nat.mul(a, b), p) : Nat}) -> {low == lo : Nat}:
  %Equal.sym(Nat, lo, Nat.mod(Nat.mul(a, b), p), elo) : {low == _ : Nat}
  %em : {low == Nat.mod(Nat.mul(a, b), _) : Nat}
  L.mod_unique(h, low, Nat.mul(a, b), mm, hl, Equal.sym(Nat, Nat.mul(a, b), Nat.add(Nat.mul(h, mm), low), e))

# The exact product is h * 2^32 + lo, with lo the wrapped product.
def exact_low(+a: Nat, +b: Nat, +h: Nat, +low: Nat, +mm: Nat, +p: Nat, +lo: Nat, +em: {mm == p : Nat}, +e: {Nat.mul(a, b) == Nat.add(Nat.mul(h, mm), low) : Nat},
  hl: N.lt(low, mm), elo: {lo == Nat.mod(Nat.mul(a, b), p) : Nat}) -> {Nat.add(Nat.mul(h, p), lo) == Nat.mul(a, b) : Nat}:
  %em : {Nat.add(Nat.mul(h, _), lo) == Nat.mul(a, b) : Nat}
  %exact_lo(a, b, h, low, mm, p, lo, em, e, hl, elo) : {Nat.add(Nat.mul(h, mm), _) == Nat.mul(a, b) : Nat}
  Equal.sym(Nat, Nat.mul(a, b), Nat.add(Nat.mul(h, mm), low), e)

# The exact high half of a * b, with the digits of a and b in base m.
def high(+a: U32, +b: U32, +m: U32) -> Nat:
  top_h(m, U32.div(a, m), U32.mod(a, m), U32.div(b, m), U32.mod(b, m))

def mulhi_at(+a: U32, +b: U32, +m: U32) -> U32:
  New.W64.mulhi.go(m, U32.div(a, m), U32.mod(a, m), U32.div(b, m), U32.mod(b, m))

def at_parts(+x: Nat, +y: Nat, +a: Nat, +b: Nat, +r: Nat, ea: {x == a : Nat}, eb: {y == b : Nat}, e: {Nat.mul(x, y) == r : Nat}) -> {Nat.mul(a, b) == r : Nat}:
  %ea : {Nat.mul(_, b) == r : Nat}
  %eb : {Nat.mul(x, _) == r : Nat}
  e

def mulhi_exact(+a: U32, +b: U32, +m: U32, +hm: N.lt(0n, U32.to_nat(m)), +base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) ->
  {Nat.add(Nat.mul(high(a, b, m), L.pow2(32n)), U32.to_nat(U32.mul(a, b))) == Nat.mul(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +x1 = U32.div(a, m)
  +x0 = U32.mod(a, m)
  +y1 = U32.div(b, m)
  +y0 = U32.mod(b, m)
  exact_low(U32.to_nat(a), U32.to_nat(b), high(a, b, m), top_low(m, x1, x0, y1, y0), Nat.mul(U32.to_nat(m), U32.to_nat(m)), L.pow2(32n), U32.to_nat(U32.mul(a, b)), base,
    at_parts(Nat.add(Nat.mul(U32.to_nat(x1), U32.to_nat(m)), U32.to_nat(x0)), Nat.add(Nat.mul(U32.to_nat(y1), U32.to_nat(m)), U32.to_nat(y0)), U32.to_nat(a), U32.to_nat(b),
      Nat.add(Nat.mul(high(a, b, m), Nat.mul(U32.to_nat(m), U32.to_nat(m))), top_low(m, x1, x0, y1, y0)), parts(a, m, hm), parts(b, m, hm),
      high_exact(m, x1, x0, y1, y0, hm, base, digit_div(a, m, hm, base), digit_mod(a, m, hm), digit_div(b, m, hm, base), digit_mod(b, m, hm))),
    high_low(m, x1, x0, y1, y0, hm, base, digit_div(a, m, hm, base), digit_mod(a, m, hm), digit_div(b, m, hm, base), digit_mod(b, m, hm)),
    L.u32_mul_mod(a, b))

def residue_as(+x: U32, +y: U32, +n: Nat, +k: Nat, ex: {y == x : U32}, en: {k == n : Nat}, h: {U32.to_nat(y) == Nat.mod(k, L.pow2(32n)) : Nat}) ->
  {U32.to_nat(x) == Nat.mod(n, L.pow2(32n)) : Nat}:
  %ex : {U32.to_nat(_) == Nat.mod(n, L.pow2(32n)) : Nat}
  %en : {U32.to_nat(y) == Nat.mod(_, L.pow2(32n)) : Nat}
  h

def digits_residue(+m: U32, +x1: U32, +x0: U32, +y1: U32, +y0: U32) ->
  {U32.to_nat(New.W64.mulhi.go(m, x1, x0, y1, y0)) == Nat.mod(top_h(m, x1, x0, y1, y0), L.pow2(32n)) : Nat}:
  +q1 = U32.div(top_u(m, x1, x0, y0), m)
  +q2 = U32.div(top_v(m, x1, x0, y1, y0), m)
  residue_as(New.W64.mulhi.go(m, x1, x0, y1, y0), U32.add(U32.add(U32.mul(x1, y1), q1), q2), top_h(m, x1, x0, y1, y0),
    Nat.add(Nat.add(Nat.mul(U32.to_nat(x1), U32.to_nat(y1)), U32.to_nat(q1)), U32.to_nat(q2)), {==}, {==},
    high_residue(U32.mul(x1, y1), q1, q2, Nat.mul(U32.to_nat(x1), U32.to_nat(y1)), L.u32_mul_mod(x1, y1)))

def mulhi_residue(+a: U32, +b: U32, +m: U32) -> {U32.to_nat(mulhi_at(a, b, m)) == Nat.mod(high(a, b, m), L.pow2(32n)) : Nat}:
  +x1 = U32.div(a, m)
  +x0 = U32.mod(a, m)
  +y1 = U32.div(b, m)
  +y0 = U32.mod(b, m)
  residue_as(mulhi_at(a, b, m), New.W64.mulhi.go(m, x1, x0, y1, y0), high(a, b, m), top_h(m, x1, x0, y1, y0), {==}, {==},
    digits_residue(m, x1, x0, y1, y0))

# Two 64-bit values
# -----------------

def middle(+x: Nat, +u: Nat, +w: Nat, +h: Nat, +lo: Nat, +p: Nat) ->
  {Nat.add(Nat.add(x, Nat.mul(u, p)), Nat.add(Nat.mul(w, p), Nat.add(Nat.mul(h, p), lo))) == Nat.add(x, Nat.add(Nat.mul(Nat.add(h, Nat.add(u, w)), p), lo)) : Nat}:
  +up = Nat.mul(u, p)
  +wp = Nat.mul(w, p)
  +hp = Nat.mul(h, p)
  +l = Nat.add(Nat.add(x, up), Nat.add(wp, Nat.add(hp, lo)))
  %N.add_mul_sym(h, Nat.add(u, w), p) : {l == Nat.add(x, Nat.add(_, lo)) : Nat}
  %N.add_mul_sym(u, w, p) : {l == Nat.add(x, Nat.add(Nat.add(hp, _), lo)) : Nat}
  %N.add_assoc_sym(hp, Nat.add(up, wp), lo) : {l == Nat.add(x, _) : Nat}
  %N.add_assoc_sym(up, wp, lo) : {l == Nat.add(x, Nat.add(hp, _)) : Nat}
  %N.add_left_comm(up, hp, Nat.add(wp, lo)) : {l == Nat.add(x, _) : Nat}
  %N.add_left_comm(wp, hp, lo) : {l == Nat.add(x, Nat.add(up, _)) : Nat}
  N.add_assoc(x, up, Nat.add(wp, Nat.add(hp, lo)))

def spread(+t: Nat, +k: Nat, +hi: Nat, +lo: Nat, +p: Nat) ->
  {Nat.add(Nat.mul(Nat.add(t, k), Nat.mul(p, p)), Nat.add(Nat.mul(hi, p), lo)) == Nat.add(Nat.mul(t, Nat.mul(p, p)), Nat.add(Nat.mul(Nat.add(Nat.mul(k, p), hi), p), lo)) : Nat}:
  +pp = Nat.mul(p, p)
  +r = Nat.add(Nat.mul(t, pp), Nat.add(Nat.mul(Nat.add(Nat.mul(k, p), hi), p), lo))
  %N.add_mul_sym(t, k, pp) : {Nat.add(_, Nat.add(Nat.mul(hi, p), lo)) == r : Nat}
  %N.add_mul_sym(Nat.mul(k, p), hi, p) : {Nat.add(Nat.add(Nat.mul(t, pp), Nat.mul(k, pp)), Nat.add(Nat.mul(hi, p), lo)) == Nat.add(Nat.mul(t, pp), Nat.add(_, lo)) : Nat}
  %N.mul_assoc_sym(k, p, p) : {Nat.add(Nat.add(Nat.mul(t, pp), Nat.mul(k, pp)), Nat.add(Nat.mul(hi, p), lo)) == Nat.add(Nat.mul(t, pp), Nat.add(Nat.add(_, Nat.mul(hi, p)), lo)) : Nat}
  %N.add_assoc_sym(Nat.mul(k, pp), Nat.mul(hi, p), lo) : {Nat.add(Nat.add(Nat.mul(t, pp), Nat.mul(k, pp)), Nat.add(Nat.mul(hi, p), lo)) == Nat.add(Nat.mul(t, pp), _) : Nat}
  N.add_assoc(Nat.mul(t, pp), Nat.mul(k, pp), Nat.add(Nat.mul(hi, p), lo))

# The columns of (ah*p + al) * (bh*p + bl), with al*bl = h*p + lo and the
# middle column reduced to k*p + hi.
def wide(+p: Nat, +ah: Nat, +al: Nat, +bh: Nat, +bl: Nat, +h: Nat, +lo: Nat, +k: Nat, +hi: Nat,
  e: {Nat.add(Nat.mul(h, p), lo) == Nat.mul(al, bl) : Nat},
  em: {Nat.add(Nat.mul(k, p), hi) == Nat.add(h, Nat.add(Nat.mul(ah, bl), Nat.mul(al, bh))) : Nat}) ->
  {Nat.add(Nat.mul(Nat.add(Nat.mul(ah, bh), k), Nat.mul(p, p)), Nat.add(Nat.mul(hi, p), lo)) == Nat.mul(Nat.add(Nat.mul(ah, p), al), Nat.add(Nat.mul(bh, p), bl)) : Nat}:
  +pp = Nat.mul(p, p)
  +x = Nat.mul(Nat.mul(ah, bh), pp)
  +u = Nat.mul(ah, bl)
  +w = Nat.mul(al, bh)
  +start = Nat.add(Nat.mul(Nat.add(Nat.mul(ah, bh), k), pp), Nat.add(Nat.mul(hi, p), lo))
  %Equal.sym(Nat, Nat.mul(Nat.add(Nat.mul(ah, p), al), Nat.add(Nat.mul(bh, p), bl)), Nat.add(Nat.add(x, Nat.mul(u, p)), Nat.add(Nat.mul(w, p), Nat.mul(al, bl))),
    School.foil(p, ah, al, bh, bl)) : {start == _ : Nat}
  %e : {start == Nat.add(Nat.add(x, Nat.mul(u, p)), Nat.add(Nat.mul(w, p), _)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(x, Nat.mul(u, p)), Nat.add(Nat.mul(w, p), Nat.add(Nat.mul(h, p), lo))),
    Nat.add(x, Nat.add(Nat.mul(Nat.add(h, Nat.add(u, w)), p), lo)), middle(x, u, w, h, lo, p)) : {start == _ : Nat}
  %em : {start == Nat.add(x, Nat.add(Nat.mul(_, p), lo)) : Nat}
  spread(Nat.mul(ah, bh), k, hi, lo, p)


# The digit base
# --------------

def pow2_add(k: Nat, +j: Nat) -> {Nat.mul(L.pow2(k), L.pow2(j)) == L.pow2(Nat.add(k, j)) : Nat}:
  match k:
    case 0n:
      N.one_mul(L.pow2(j))
    case 1n+ +i:
      %N.double_mul(L.pow2(i), L.pow2(j)) : {_ == Nat.double(L.pow2(Nat.add(i, j))) : Nat}
      Equal.cong(Nat, Nat, Nat.double, Nat.mul(L.pow2(i), L.pow2(j)), L.pow2(Nat.add(i, j)), pow2_add(i, j))

def square_at(+k: Nat, +n: Nat, +x: Nat, ex: {L.pow2(k) == x : Nat}, en: {Nat.add(k, k) == n : Nat}) -> {Nat.mul(x, x) == L.pow2(n) : Nat}:
  %ex : {Nat.mul(_, _) == L.pow2(n) : Nat}
  %en : {Nat.mul(L.pow2(k), L.pow2(k)) == L.pow2(_) : Nat}
  pow2_add(k, k)

def scale_mul(k: Nat, +x: Nat) -> {Nat.mul(x, L.pow2(k)) == New.W64.scale(k, x) : Nat}:
  match k:
    case 0n:
      N.mul_one(x)
    case 1n+ +i:
      %N.mul_double_sym(x, L.pow2(i)) : {_ == Nat.double(New.W64.scale(i, x)) : Nat}
      Equal.cong(Nat, Nat, Nat.double, Nat.mul(x, L.pow2(i)), New.W64.scale(i, x), scale_mul(i, x))

def value_at(+n: Nat, +h: Nat, +l: Nat, +x: Nat, e: {Nat.add(l, New.W64.scale(n, h)) == x : Nat}) -> {Nat.add(Nat.mul(h, L.pow2(n)), l) == x : Nat}:
  %e : {Nat.add(Nat.mul(h, L.pow2(n)), l) == _ : Nat}
  %scale_mul(n, h) : {Nat.add(Nat.mul(h, L.pow2(n)), l) == Nat.add(l, _) : Nat}
  N.add_comm(Nat.mul(h, L.pow2(n)), l)

def value(+h: U32, +l: U32) -> {Nat.add(Nat.mul(U32.to_nat(h), L.pow2(32n)), U32.to_nat(l)) == Word.to_nat(64n, H.word(New.W64{h, l})) : Nat}:
  value_at(32n, U32.to_nat(h), U32.to_nat(l), Word.to_nat(64n, H.word(New.W64{h, l})), Shift.ref_to_nat(New.W64{h, l}))

def high_word(+ah: U32, +al: U32, +bh: U32, +bl: U32, +m: U32) -> U32:
  U32.add(mulhi_at(al, bl, m), U32.add(U32.mul(ah, bl), U32.mul(al, bh)))

def high_word_nat(+ah: U32, +al: U32, +bh: U32, +bl: U32, +m: U32) ->
  {U32.to_nat(high_word(ah, al, bh, bl, m)) == Nat.mod(Nat.add(high(al, bl, m), Nat.add(Nat.mul(U32.to_nat(ah), U32.to_nat(bl)), Nat.mul(U32.to_nat(al), U32.to_nat(bh)))), L.pow2(32n)) : Nat}:
  +mid = U32.add(U32.mul(ah, bl), U32.mul(al, bh))
  +midn = Nat.add(Nat.mul(U32.to_nat(ah), U32.to_nat(bl)), Nat.mul(U32.to_nat(al), U32.to_nat(bh)))
  residue_as(high_word(ah, al, bh, bl, m), U32.add(mulhi_at(al, bl, m), mid), Nat.add(high(al, bl, m), Nat.add(Nat.mul(U32.to_nat(ah), U32.to_nat(bl)), Nat.mul(U32.to_nat(al), U32.to_nat(bh)))), Nat.add(high(al, bl, m), midn), {==}, {==},
    residue_add(mulhi_at(al, bl, m), U32.add(U32.mul(ah, bl), U32.mul(al, bh)), high(al, bl, m),
    Nat.add(Nat.mul(U32.to_nat(ah), U32.to_nat(bl)), Nat.mul(U32.to_nat(al), U32.to_nat(bh))),
    mulhi_residue(al, bl, m),
    residue_add(U32.mul(ah, bl), U32.mul(al, bh), Nat.mul(U32.to_nat(ah), U32.to_nat(bl)), Nat.mul(U32.to_nat(al), U32.to_nat(bh)),
      L.u32_mul_mod(ah, bl), L.u32_mul_mod(al, bh))))

def middle_split(+s: Nat, +p: Nat, +hi: Nat, e: {hi == Nat.mod(s, p) : Nat}) -> {Nat.add(Nat.mul(Nat.div(s, p), p), hi) == s : Nat}:
  %Equal.sym(Nat, hi, Nat.mod(s, p), e) : {Nat.add(Nat.mul(Nat.div(s, p), p), _) == s : Nat}
  School.split(s, p)

# x = r mod q when x + k*pp is the product of a and b.
def reduce(+k: Nat, +pp: Nat, +q: Nat, +x: Nat, +y: Nat, +a: Nat, +b: Nat, +wa: Nat, +wb: Nat, epp: {pp == q : Nat}, ey: {x == y : Nat},
  ea: {a == wa : Nat}, eb: {b == wb : Nat}, hy: N.lt(y, q), e: {Nat.add(Nat.mul(k, pp), x) == Nat.mul(a, b) : Nat}) ->
  {y == Nat.mod(Nat.mul(wa, wb), q) : Nat}:
  L.mod_unique(k, y, Nat.mul(wa, wb), q, hy,
    (%epp : {Nat.add(Nat.mul(k, _), y) == Nat.mul(wa, wb) : Nat}
    %ey : {Nat.add(Nat.mul(k, pp), _) == Nat.mul(wa, wb) : Nat}
    %ea : {Nat.add(Nat.mul(k, pp), x) == Nat.mul(_, wb) : Nat}
    %eb : {Nat.add(Nat.mul(k, pp), x) == Nat.mul(a, _) : Nat}
    e))

def product_nat(+p: Nat, +q: Nat, +ah: Nat, +al: Nat, +bh: Nat, +bl: Nat, +h: Nat, +lo: Nat, +hi: Nat, +y: Nat, +wa: Nat, +wb: Nat,
  epp: {Nat.mul(p, p) == q : Nat}, ey: {Nat.add(Nat.mul(hi, p), lo) == y : Nat}, ea: {Nat.add(Nat.mul(ah, p), al) == wa : Nat},
  eb: {Nat.add(Nat.mul(bh, p), bl) == wb : Nat}, hy: N.lt(y, q), e: {Nat.add(Nat.mul(h, p), lo) == Nat.mul(al, bl) : Nat},
  eh: {hi == Nat.mod(Nat.add(h, Nat.add(Nat.mul(ah, bl), Nat.mul(al, bh))), p) : Nat}) -> {y == Nat.mod(Nat.mul(wa, wb), q) : Nat}:
  +s = Nat.add(h, Nat.add(Nat.mul(ah, bl), Nat.mul(al, bh)))
  +k = Nat.div(s, p)
  reduce(Nat.add(Nat.mul(ah, bh), k), Nat.mul(p, p), q, Nat.add(Nat.mul(hi, p), lo), y, Nat.add(Nat.mul(ah, p), al), Nat.add(Nat.mul(bh, p), bl), wa, wb,
    epp, ey, ea, eb, hy, wide(p, ah, al, bh, bl, h, lo, k, hi, e, middle_split(s, p, hi, eh)))

def product(+ah: U32, +al: U32, +bh: U32, +bl: U32, +m: U32, +hm: N.lt(0n, U32.to_nat(m)), +base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat},
  epp: {Nat.mul(L.pow2(32n), L.pow2(32n)) == L.pow2(64n) : Nat}) ->
  {Word.to_nat(64n, H.word(New.W64{high_word(ah, al, bh, bl, m), U32.mul(al, bl)})) ==
    Nat.mod(Nat.mul(Word.to_nat(64n, H.word(New.W64{ah, al})), Word.to_nat(64n, H.word(New.W64{bh, bl}))), L.pow2(64n)) : Nat}:
  +hi = high_word(ah, al, bh, bl, m)
  +lo = U32.mul(al, bl)
  product_nat(L.pow2(32n), L.pow2(64n), U32.to_nat(ah), U32.to_nat(al), U32.to_nat(bh), U32.to_nat(bl), high(al, bl, m), U32.to_nat(lo), U32.to_nat(hi),
    Word.to_nat(64n, H.word(New.W64{hi, lo})), Word.to_nat(64n, H.word(New.W64{ah, al})), Word.to_nat(64n, H.word(New.W64{bh, bl})),
    epp, value(hi, lo), value(ah, al), value(bh, bl), L.word_to_nat_lt(64n, H.word(New.W64{hi, lo})),
    mulhi_exact(al, bl, m, hm, base), high_word_nat(ah, al, bh, bl, m))

# The word of n bits whose only set bit is bit k.
def single(n: Nat, k: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match k:
        case 0n:
          WCon{True{}, Word.zero(p)}
        case 1n+i:
          WCon{False{}, single(p, i)}

def single_none(+k: Nat, h: N.lt(k, 0n)) -> {L.pow2(k) == 0n : Nat}:
  Empty.absurd({L.pow2(k) == 0n : Nat}, N.lt_zero(k)(h))

def single_nat(n: Nat, k: Nat, h: N.lt(k, n)) -> {L.pow2(k) == Word.to_nat(n, single(n, k)) : Nat}:
  match n:
    case 0n:
      single_none(k, h)
    case 1n+ +p:
      match k:
        case 0n:
          %Equal.sym(Nat, Word.to_nat(p, Word.zero(p)), 0n, L.word_zero_nat(p)) : {1n == 1n+Nat.double(_) : Nat}
          {==}
        case 1n+ +i:
          Equal.cong(Nat, Nat, Nat.double, L.pow2(i), Word.to_nat(p, single(p, i)), single_nat(p, i, h))

def word_value(+w: Word(32n), +m: U32, +x: Nat, h: {x == Word.to_nat(32n, w) : Nat}, e: {U32{w} == m : U32}) -> {x == U32.to_nat(m) : Nat}:
  %e : {x == U32.to_nat(_) : Nat}
  h

def base_value(+m: U32, e: {U32{single(32n, 16n)} == m : U32}) -> {L.pow2(16n) == U32.to_nat(m) : Nat}:
  word_value(single(32n, 16n), m, L.pow2(16n), single_nat(32n, 16n, {==}), e)

def base_square(+m: U32, e: {U32{single(32n, 16n)} == m : U32}) -> {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}:
  square_at(16n, 32n, U32.to_nat(m), base_value(m, e), {==})

def half_square() -> {Nat.mul(L.pow2(32n), L.pow2(32n)) == L.pow2(64n) : Nat}:
  square_at(32n, 64n, L.pow2(32n), {==}, {==})

def base_pos(+m: U32, e: {U32{single(32n, 16n)} == m : U32}) -> N.lt(0n, U32.to_nat(m)):
  %e : N.lt(0n, U32.to_nat(_))
  {==}

def ref_mul_halves(+m: U32, +e: {U32{single(32n, 16n)} == m : U32}, +ah: U32, +al: U32, +bh: U32, +bl: U32) ->
  {H.word(New.W64{high_word(ah, al, bh, bl, m), U32.mul(al, bl)}) == Word.mul(64n, H.word(New.W64{ah, al}), H.word(New.W64{bh, bl})) : Word(64n)}:
  +wa = H.word(New.W64{ah, al})
  +wb = H.word(New.W64{bh, bl})
  +z = H.word(New.W64{high_word(ah, al, bh, bl, m), U32.mul(al, bl)})
  L.word_to_nat_inj(64n, z, Word.mul(64n, wa, wb),
    Equal.trans(Nat, Word.to_nat(64n, z), Nat.mod(Nat.mul(Word.to_nat(64n, wa), Word.to_nat(64n, wb)), L.pow2(64n)), Word.to_nat(64n, Word.mul(64n, wa, wb)),
      product(ah, al, bh, bl, m, base_pos(m, e), base_square(m, e), half_square()),
      Equal.sym(Nat, Word.to_nat(64n, Word.mul(64n, wa, wb)), Nat.mod(Nat.mul(Word.to_nat(64n, wa), Word.to_nat(64n, wb)), L.pow2(64n)),
        L.word_mul_mod(64n, wa, wb))))

def ref_mul(a: New.W64, b: New.W64) -> {H.word(New.W64.mul(a, b)) == Word.mul(64n, H.word(a), H.word(b)) : Word(64n)}:
  match a b:
    case New.W64{ah, al} New.W64{bh, bl}:
      ref_mul_halves(65536, {==}, ah, al, bh, bl)
