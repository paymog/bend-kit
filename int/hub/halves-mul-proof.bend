# Generated from int/halves-mul-proof.bend by python3 scripts/gen-int-hub-proof.py.
import Base
import bend-kit-int@0.3.1.0/int.bend as New
import ./halves-proof.bend as H
import ./halves-shift-proof.bend as Shift
import ../school-proof.bend as School
import ../carry-proof.bend as Carry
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

# Unsigned overflow
# -----------------

# n = q*m + r reaches m exactly when q is not zero.
def reaches(q: Nat, +m: Nat, +r: Nat, +n: Nat, +hr: N.lt(r, m), +e: {Nat.add(Nat.mul(q, m), r) == n : Nat}) ->
  {Bool.not(Nat.is_eq(q, 0n)) == Bool.not(Nat.is_lt(n, m)) : Bool}:
  match q:
    case 0n:
      %e : {False{} == Bool.not(Nat.is_lt(_, m)) : Bool}
      %N.zero_mul_sym(m) : {False{} == Bool.not(Nat.is_lt(Nat.add(_, r), m)) : Bool}
      %N.zero_add_sym(r) : {False{} == Bool.not(Nat.is_lt(_, m)) : Bool}
      %Equal.sym(Bool, Nat.is_lt(r, m), True{}, hr) : {False{} == Bool.not(_) : Bool}
      {==}
    case 1n+ +p:
      %e : {True{} == Bool.not(Nat.is_lt(_, m)) : Bool}
      %Equal.sym(Bool, Nat.is_lt(Nat.add(Nat.mul(1n+p, m), r), m), False{},
        N.not_lt_of_le(m, Nat.add(Nat.mul(1n+p, m), r), N.le_trans(m, Nat.mul(1n+p, m), Nat.add(Nat.mul(1n+p, m), r),
          (%N.one_mul(m) : N.le(_, Nat.mul(1n+p, m))
            N.mul_le_mul_right(1n, 1n+p, m, N.succ_le_succ(0n, p, N.zero_le(p)))),
          N.le_add_right(Nat.mul(1n+p, m), r)))) : {True{} == Bool.not(_) : Bool}
      {==}

def high_small(+a: U32, +b: U32, +m: U32, +hm: N.lt(0n, U32.to_nat(m)), +base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) ->
  N.lt(high(a, b, m), L.pow2(32n)):
  +p = L.pow2(32n)
  +h = high(a, b, m)
  +ab = Nat.mul(U32.to_nat(a), U32.to_nat(b))
  N.lt_of_mul_lt_mul_right(h, p, p,
    N.lt_of_le_of_lt(Nat.mul(h, p), ab, Nat.mul(p, p),
      (%mulhi_exact(a, b, m, hm, base) : N.le(Nat.mul(h, p), _)
        N.le_add_right(Nat.mul(h, p), U32.to_nat(U32.mul(a, b)))),
      N.mul_lt_mul_of_lt_of_lt(U32.to_nat(a), U32.to_nat(b), p, p, L.u32_to_nat_lt(a), L.u32_to_nat_lt(b))))

def mulhi_nat(+a: U32, +b: U32, +m: U32, +hm: N.lt(0n, U32.to_nat(m)), +base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) ->
  {U32.to_nat(mulhi_at(a, b, m)) == high(a, b, m) : Nat}:
  Equal.trans(Nat, U32.to_nat(mulhi_at(a, b, m)), Nat.mod(high(a, b, m), L.pow2(32n)), high(a, b, m), mulhi_residue(a, b, m),
    N.mod_eq_of_lt(high(a, b, m), L.pow2(32n), high_small(a, b, m, hm, base)))

def reach_word(+a: Word(32n), +b: Word(32n)) -> {Cmp.is_lt(Word.cmp(32n, Word.add(32n, a, b), a)) == Bool.not(Nat.is_lt(Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)), L.pow2(32n))) : Bool}:
  Carry.word_add_overflow(32n, a, b)

def reach_nat(+a: Word(32n), +b: Word(32n)) -> {Bool.not(Nat.is_lt(Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)), L.pow2(32n))) == Bool.not(Nat.is_lt(Nat.add(U32.to_nat(U32{a}), U32.to_nat(U32{b})), L.pow2(32n))) : Bool}:
  %L.u32_to_nat_word(a) : {Bool.not(Nat.is_lt(Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)), L.pow2(32n))) == Bool.not(Nat.is_lt(Nat.add(_, U32.to_nat(U32{b})), L.pow2(32n))) : Bool}
  %L.u32_to_nat_word(b) : {Bool.not(Nat.is_lt(Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)), L.pow2(32n))) == Bool.not(Nat.is_lt(Nat.add(Word.to_nat(32n, a), _), L.pow2(32n))) : Bool}
  {==}

def reach_lt(-a: Word(32n), -b: Word(32n)) -> {U32.is_lt(U32.add(U32{a}, U32{b}), U32{a}) == Cmp.is_lt(Word.cmp(32n, Word.add(32n, a, b), a)) : Bool}:
  {==}

def add_reaches(h: U32, y: U32) -> {U32.is_lt(U32.add(h, y), h) == Bool.not(Nat.is_lt(Nat.add(U32.to_nat(h), U32.to_nat(y)), L.pow2(32n))) : Bool}:
  match h y:
    case U32{+a} U32{+b}:
      +w = Cmp.is_lt(Word.cmp(32n, Word.add(32n, a, b), a))
      +s = Bool.not(Nat.is_lt(Nat.add(Word.to_nat(32n, a), Word.to_nat(32n, b)), L.pow2(32n)))
      +r = Bool.not(Nat.is_lt(Nat.add(U32.to_nat(U32{a}), U32.to_nat(U32{b})), L.pow2(32n)))
      Equal.trans(Bool, U32.is_lt(U32.add(U32{a}, U32{b}), U32{a}), w, r, reach_lt(a, b), Equal.trans(Bool, w, s, r, reach_word(a, b), reach_nat(a, b)))

# x*y + c reaches p, with x*y = h*p + lo.
def part_nat(h: Nat, +p: Nat, +lo: Nat, +xy: Nat, +c: Nat, +e: {Nat.add(Nat.mul(h, p), lo) == xy : Nat}) ->
  {Bool.or(Bool.not(Nat.is_eq(h, 0n)), Bool.not(Nat.is_lt(Nat.add(c, lo), p))) == Bool.not(Nat.is_lt(Nat.add(c, xy), p)) : Bool}:
  match h:
    case 0n:
      %e : {Bool.not(Nat.is_lt(Nat.add(c, lo), p)) == Bool.not(Nat.is_lt(Nat.add(c, _), p)) : Bool}
      %N.zero_mul_sym(p) : {Bool.not(Nat.is_lt(Nat.add(c, lo), p)) == Bool.not(Nat.is_lt(Nat.add(c, Nat.add(_, lo)), p)) : Bool}
      %N.zero_add_sym(lo) : {Bool.not(Nat.is_lt(Nat.add(c, lo), p)) == Bool.not(Nat.is_lt(Nat.add(c, _), p)) : Bool}
      {==}
    case 1n+ +k:
      +big : N.le(p, xy) = (
        %e : N.le(p, _)
        N.le_trans(p, Nat.mul(1n+k, p), Nat.add(Nat.mul(1n+k, p), lo),
          (%N.one_mul(p) : N.le(_, Nat.mul(1n+k, p))
            N.mul_le_mul_right(1n, 1n+k, p, N.succ_le_succ(0n, k, N.zero_le(k)))),
          N.le_add_right(Nat.mul(1n+k, p), lo)))
      %Equal.sym(Bool, Nat.is_lt(Nat.add(c, xy), p), False{},
        N.not_lt_of_le(p, Nat.add(c, xy), N.le_trans(p, xy, Nat.add(c, xy), big, N.le_add_left(xy, c)))) : {True{} == Bool.not(_) : Bool}
      {==}

def is_zero_nat(+x: U32) -> {U32.is_eq(x, 0) == Nat.is_eq(U32.to_nat(x), 0n) : Bool}:
  L.u32_is_eq_nat(x, 0)

def part_at(+x: U32, +y: U32, +h: U32, +m: U32) -> Bool:
  Bool.or(Bool.not(U32.is_eq(mulhi_at(x, y, m), 0)), U32.is_lt(U32.add(h, U32.mul(x, y)), h))

def part_unfold(+x: U32, +y: U32, +h: U32, +m: U32) ->
  {part_at(x, y, h, m) == Bool.or(Bool.not(U32.is_eq(mulhi_at(x, y, m), 0)), U32.is_lt(U32.add(h, U32.mul(x, y)), h)) : Bool}:
  {==}

def part_as(+t: Bool, +z: Bool, +c: Bool, +hi: Nat, +h: Nat, +s: Bool, +r: Bool, et: {t == Bool.or(Bool.not(z), c) : Bool}, ez: {z == Nat.is_eq(hi, 0n) : Bool}, eh: {hi == h : Nat}, ec: {c == s : Bool},
  e: {Bool.or(Bool.not(Nat.is_eq(h, 0n)), s) == r : Bool}) -> {t == r : Bool}:
  %Equal.sym(Bool, t, Bool.or(Bool.not(z), c), et) : {_ == r : Bool}
  %Equal.sym(Bool, z, Nat.is_eq(hi, 0n), ez) : {Bool.or(Bool.not(_), c) == r : Bool}
  %Equal.sym(Nat, hi, h, eh) : {Bool.or(Bool.not(Nat.is_eq(_, 0n)), c) == r : Bool}
  %Equal.sym(Bool, c, s, ec) : {Bool.or(Bool.not(Nat.is_eq(h, 0n)), _) == r : Bool}
  e

def part(+x: U32, +y: U32, +h: U32, +m: U32, +hm: N.lt(0n, U32.to_nat(m)), +base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) ->
  {part_at(x, y, h, m) == Bool.not(Nat.is_lt(Nat.add(U32.to_nat(h), Nat.mul(U32.to_nat(x), U32.to_nat(y))), L.pow2(32n))) : Bool}:
  +p = L.pow2(32n)
  +lo = U32.mul(x, y)
  part_as(part_at(x, y, h, m), U32.is_eq(mulhi_at(x, y, m), 0), U32.is_lt(U32.add(h, lo), h), U32.to_nat(mulhi_at(x, y, m)), high(x, y, m),
    Bool.not(Nat.is_lt(Nat.add(U32.to_nat(h), U32.to_nat(lo)), p)), Bool.not(Nat.is_lt(Nat.add(U32.to_nat(h), Nat.mul(U32.to_nat(x), U32.to_nat(y))), p)),
    part_unfold(x, y, h, m), is_zero_nat(mulhi_at(x, y, m)), mulhi_nat(x, y, m, hm, base), add_reaches(h, lo),
    part_nat(high(x, y, m), p, U32.to_nat(lo), Nat.mul(U32.to_nat(x), U32.to_nat(y)), U32.to_nat(h), mulhi_exact(x, y, m, hm, base)))

def drop_left(+a: Nat, +b: Nat, +w: Nat, e: {0n == a : Nat}) -> {w == Nat.add(Nat.mul(a, b), w) : Nat}:
  %e : {w == Nat.add(Nat.mul(_, b), w) : Nat}
  %N.zero_mul_sym(b) : {w == Nat.add(_, w) : Nat}
  N.zero_add_sym(w)

def drop_right(+a: Nat, +b: Nat, +w: Nat, e: {0n == b : Nat}) -> {w == Nat.add(w, Nat.mul(a, b)) : Nat}:
  %e : {w == Nat.add(w, Nat.mul(a, _)) : Nat}
  %N.mul_zero_sym(a) : {w == Nat.add(w, _) : Nat}
  N.add_zero_sym(w)

def product_zero_left(+a: Nat, +b: Nat, e: {0n == a : Nat}) -> {0n == Nat.mul(a, b) : Nat}:
  %e : {0n == Nat.mul(_, b) : Nat}
  N.zero_mul_sym(b)

def product_zero_right(+a: Nat, +b: Nat, e: {0n == b : Nat}) -> {0n == Nat.mul(a, b) : Nat}:
  %e : {0n == Nat.mul(a, _) : Nat}
  N.mul_zero_sym(a)

# With no top column, the product overflows when the middle column does.
def middle_only(+x: Nat, +k: Nat, +n: Bool, +s: Bool, ex: {0n == x : Nat}, e1: {Bool.not(Nat.is_eq(Nat.add(x, k), 0n)) == n : Bool},
  e2: {Bool.not(Nat.is_eq(k, 0n)) == s : Bool}) -> {s == n : Bool}:
  %e2 : {_ == n : Bool}
  %e1 : {Bool.not(Nat.is_eq(k, 0n)) == _ : Bool}
  %ex : {Bool.not(Nat.is_eq(k, 0n)) == Bool.not(Nat.is_eq(Nat.add(_, k), 0n)) : Bool}
  %N.zero_add_sym(k) : {Bool.not(Nat.is_eq(k, 0n)) == Bool.not(Nat.is_eq(_, 0n)) : Bool}
  {==}

def top_nonzero(a: Nat, b: Nat, +k: Nat, +n: Bool, ha: {Nat.is_eq(a, 0n) == False{} : Bool}, hb: {Nat.is_eq(b, 0n) == False{} : Bool},
  e: {Bool.not(Nat.is_eq(Nat.add(Nat.mul(a, b), k), 0n)) == n : Bool}) -> {True{} == n : Bool}:
  match a b:
    case 0n _:
      Empty.absurd({True{} == n : Bool}, N.zero_ne_succ(0n)(Equal.cong(Bool, Nat, v => Bool.pick(Nat, v, 0n, 1n), True{}, False{}, ha)))
    case 1n+a 0n:
      Empty.absurd({True{} == n : Bool}, N.zero_ne_succ(0n)(Equal.cong(Bool, Nat, v => Bool.pick(Nat, v, 0n, 1n), True{}, False{}, hb)))
    case 1n+a 1n+b:
      e

def over_top(+p: Nat, +ah: Nat, +al: Nat, +bh: Nat, +bl: Nat, +h: Nat, +lo: Nat, hp: N.lt(0n, p), +hlo: N.lt(lo, p),
  e: {Nat.add(Nat.mul(h, p), lo) == Nat.mul(al, bl) : Nat}) ->
  {Bool.not(Nat.is_eq(Nat.add(Nat.mul(ah, bh), Nat.div(Nat.add(h, Nat.add(Nat.mul(ah, bl), Nat.mul(al, bh))), p)), 0n)) ==
    Bool.not(Nat.is_lt(Nat.mul(Nat.add(Nat.mul(ah, p), al), Nat.add(Nat.mul(bh, p), bl)), Nat.mul(p, p))) : Bool}:
  +s = Nat.add(h, Nat.add(Nat.mul(ah, bl), Nat.mul(al, bh)))
  +hi = Nat.mod(s, p)
  reaches(Nat.add(Nat.mul(ah, bh), Nat.div(s, p)), Nat.mul(p, p), Nat.add(Nat.mul(hi, p), lo), Nat.mul(Nat.add(Nat.mul(ah, p), al), Nat.add(Nat.mul(bh, p), bl)),
    low_fits(p, hi, lo, School.mod_small(s, p, hp), hlo), wide(p, ah, al, bh, bl, h, lo, Nat.div(s, p), hi, e, School.split(s, p)))

def over_middle(+s: Nat, +p: Nat, hp: N.lt(0n, p)) -> {Bool.not(Nat.is_eq(Nat.div(s, p), 0n)) == Bool.not(Nat.is_lt(s, p)) : Bool}:
  reaches(Nat.div(s, p), p, Nat.mod(s, p), s, School.mod_small(s, p, hp), School.split(s, p))

def column_as(+t: Bool, +c: Nat, +x: Nat, +mid: Nat, +p: Nat, em: {x == mid : Nat}, e: {t == Bool.not(Nat.is_lt(Nat.add(c, x), p)) : Bool}) ->
  {t == Bool.not(Nat.is_lt(Nat.add(c, mid), p)) : Bool}:
  %em : {t == Bool.not(Nat.is_lt(Nat.add(c, _), p)) : Bool}
  e

def column_none(+a1: Nat, +b0: Nat, +a0: Nat, +b1: Nat, +h: Nat, +p: Nat, za: {0n == a1 : Nat}, zb: {0n == b1 : Nat}, hh: N.lt(h, p)) ->
  {False{} == Bool.not(Nat.is_lt(Nat.add(h, Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1))), p)) : Bool}:
  %drop_left(a1, b0, Nat.mul(a0, b1), za) : {False{} == Bool.not(Nat.is_lt(Nat.add(h, _), p)) : Bool}
  %drop_right(a0, b1, h, zb) : {False{} == Bool.not(Nat.is_lt(_, p)) : Bool}
  %Equal.sym(Bool, Nat.is_lt(h, p), True{}, hh) : {False{} == Bool.not(_) : Bool}
  {==}

# l and r are the checks with only the low or only the high half of a in the middle column.
def high_pick(az: Bool, bz: Bool, l: Bool, r: Bool) -> Bool:
  match az bz:
    case True{} True{}:
      False{}
    case True{} False{}:
      l
    case False{} True{}:
      r
    case False{} False{}:
      True{}

def high_cases(az: Bool, bz: Bool, +a1: Nat, +a0: Nat, +b1: Nat, +b0: Nat, +h: Nat, +p: Nat, +l: Bool, +r: Bool, +n: Bool, hh: N.lt(h, p),
  +ea: {Nat.is_eq(a1, 0n) == az : Bool}, +eb: {Nat.is_eq(b1, 0n) == bz : Bool},
  el: {l == Bool.not(Nat.is_lt(Nat.add(h, Nat.mul(a0, b1)), p)) : Bool}, er: {r == Bool.not(Nat.is_lt(Nat.add(h, Nat.mul(a1, b0)), p)) : Bool},
  mid: {Bool.not(Nat.is_eq(Nat.div(Nat.add(h, Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1))), p), 0n)) == Bool.not(Nat.is_lt(Nat.add(h, Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1))), p)) : Bool},
  top: {Bool.not(Nat.is_eq(Nat.add(Nat.mul(a1, b1), Nat.div(Nat.add(h, Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1))), p)), 0n)) == n : Bool}) ->
  {high_pick(az, bz, l, r) == n : Bool}:
  match az bz:
    case True{} True{}:
      +s = Nat.add(h, Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1)))
      +t = Bool.not(Nat.is_lt(s, p))
      +za = Equal.sym(Nat, a1, 0n, N.eq_of_is_eq(a1, 0n, ea))
      +zb = Equal.sym(Nat, b1, 0n, N.eq_of_is_eq(b1, 0n, eb))
      Equal.trans(Bool, False{}, t, n, column_none(a1, b0, a0, b1, h, p, za, zb, hh),
        middle_only(Nat.mul(a1, b1), Nat.div(s, p), n, t, product_zero_left(a1, b1, za), top, mid))
    case True{} False{}:
      +s = Nat.add(h, Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1)))
      +t = Bool.not(Nat.is_lt(s, p))
      +za = Equal.sym(Nat, a1, 0n, N.eq_of_is_eq(a1, 0n, ea))
      Equal.trans(Bool, l, t, n, column_as(l, h, Nat.mul(a0, b1), Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1)), p, drop_left(a1, b0, Nat.mul(a0, b1), za), el),
        middle_only(Nat.mul(a1, b1), Nat.div(s, p), n, t, product_zero_left(a1, b1, za), top, mid))
    case False{} True{}:
      +s = Nat.add(h, Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1)))
      +t = Bool.not(Nat.is_lt(s, p))
      +zb = Equal.sym(Nat, b1, 0n, N.eq_of_is_eq(b1, 0n, eb))
      Equal.trans(Bool, r, t, n, column_as(r, h, Nat.mul(a1, b0), Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1)), p, drop_right(a0, b1, Nat.mul(a1, b0), zb), er),
        middle_only(Nat.mul(a1, b1), Nat.div(s, p), n, t, product_zero_right(a1, b1, zb), top, mid))
    case False{} False{}:
      top_nonzero(a1, b1, Nat.div(Nat.add(h, Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1))), p), n, ea, eb, top)

def part_low(+x: U32, +y: U32, +h: U32, +c: Nat, +m: U32, +hm: N.lt(0n, U32.to_nat(m)), +base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat},
  eh: {U32.to_nat(h) == c : Nat}) -> {part_at(x, y, h, m) == Bool.not(Nat.is_lt(Nat.add(c, Nat.mul(U32.to_nat(x), U32.to_nat(y))), L.pow2(32n))) : Bool}:
  %eh : {part_at(x, y, h, m) == Bool.not(Nat.is_lt(Nat.add(_, Nat.mul(U32.to_nat(x), U32.to_nat(y))), L.pow2(32n))) : Bool}
  part(x, y, h, m, hm, base)

def over_as(+x: Nat, +y: Nat, +q: Nat, +a: Nat, +b: Nat, +w: Nat, +t: Bool, ea: {x == a : Nat}, eb: {y == b : Nat}, eq: {q == w : Nat},
  e: {t == Bool.not(Nat.is_lt(Nat.mul(x, y), q)) : Bool}) -> {t == Bool.not(Nat.is_lt(Nat.mul(a, b), w)) : Bool}:
  %ea : {t == Bool.not(Nat.is_lt(Nat.mul(_, b), w)) : Bool}
  %eb : {t == Bool.not(Nat.is_lt(Nat.mul(x, _), w)) : Bool}
  %eq : {t == Bool.not(Nat.is_lt(Nat.mul(x, y), _)) : Bool}
  e

def over_exact(+m: U32, +e: {U32{single(32n, 16n)} == m : U32}, +ah: U32, +al: U32, +bh: U32, +bl: U32, +hp: N.lt(0n, L.pow2(32n))) ->
  {high_pick(U32.is_eq(ah, 0), U32.is_eq(bh, 0), part_at(al, bh, mulhi_at(al, bl, m), m), part_at(ah, bl, mulhi_at(al, bl, m), m)) == Bool.not(Nat.is_lt(Nat.mul(Nat.add(Nat.mul(U32.to_nat(ah), L.pow2(32n)), U32.to_nat(al)), Nat.add(Nat.mul(U32.to_nat(bh), L.pow2(32n)), U32.to_nat(bl))), Nat.mul(L.pow2(32n), L.pow2(32n)))) : Bool}:
  +p = L.pow2(32n)
  +hm = base_pos(m, e)
  +base = base_square(m, e)
  +h = high(al, bl, m)
  +a1 = U32.to_nat(ah)
  +a0 = U32.to_nat(al)
  +b1 = U32.to_nat(bh)
  +b0 = U32.to_nat(bl)
  high_cases(U32.is_eq(ah, 0), U32.is_eq(bh, 0), a1, a0, b1, b0, h, p, part_at(al, bh, mulhi_at(al, bl, m), m), part_at(ah, bl, mulhi_at(al, bl, m), m),
    Bool.not(Nat.is_lt(Nat.mul(Nat.add(Nat.mul(a1, p), a0), Nat.add(Nat.mul(b1, p), b0)), Nat.mul(p, p))), high_small(al, bl, m, hm, base),
    Equal.sym(Bool, U32.is_eq(ah, 0), Nat.is_eq(a1, 0n), is_zero_nat(ah)), Equal.sym(Bool, U32.is_eq(bh, 0), Nat.is_eq(b1, 0n), is_zero_nat(bh)),
    part_low(al, bh, mulhi_at(al, bl, m), h, m, hm, base, mulhi_nat(al, bl, m, hm, base)), part_low(ah, bl, mulhi_at(al, bl, m), h, m, hm, base, mulhi_nat(al, bl, m, hm, base)),
    over_middle(Nat.add(h, Nat.add(Nat.mul(a1, b0), Nat.mul(a0, b1))), p, hp),
    over_top(p, a1, a0, b1, b0, h, U32.to_nat(U32.mul(al, bl)), hp, L.u32_to_nat_lt(U32.mul(al, bl)), mulhi_exact(al, bl, m, hm, base)))

def over_halves(+m: U32, +e: {U32{single(32n, 16n)} == m : U32}, +ah: U32, +al: U32, +bh: U32, +bl: U32) ->
  {high_pick(U32.is_eq(ah, 0), U32.is_eq(bh, 0), part_at(al, bh, mulhi_at(al, bl, m), m), part_at(ah, bl, mulhi_at(al, bl, m), m)) ==
    Bool.not(Nat.is_lt(Nat.mul(Word.to_nat(64n, H.word(New.W64{ah, al})), Word.to_nat(64n, H.word(New.W64{bh, bl}))), L.pow2(64n))) : Bool}:
  +p = L.pow2(32n)
  over_as(Nat.add(Nat.mul(U32.to_nat(ah), p), U32.to_nat(al)), Nat.add(Nat.mul(U32.to_nat(bh), p), U32.to_nat(bl)), Nat.mul(p, p),
    Word.to_nat(64n, H.word(New.W64{ah, al})), Word.to_nat(64n, H.word(New.W64{bh, bl})), L.pow2(64n),
    high_pick(U32.is_eq(ah, 0), U32.is_eq(bh, 0), part_at(al, bh, mulhi_at(al, bl, m), m), part_at(ah, bl, mulhi_at(al, bl, m), m)), value(ah, al), value(bh, bl), half_square(), over_exact(m, e, ah, al, bh, bl, L.u32_to_nat_lt(0)))

def over_unfold(az: Bool, bz: Bool, +ah: U32, +al: U32, +bh: U32, +bl: U32) ->
  {New.W64.mul_ov.high(az, bz, ah, al, bh, bl) == high_pick(az, bz, New.W64.mul_ov.part(al, bh, New.W64.mulhi(al, bl)), New.W64.mul_ov.part(ah, bl, New.W64.mulhi(al, bl))) : Bool}:
  match az bz:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def over_base(+ah: U32, +al: U32, +bh: U32, +bl: U32) -> {New.W64.mul_ov.u(New.W64{ah, al}, New.W64{bh, bl}) == high_pick(U32.is_eq(ah, 0), U32.is_eq(bh, 0), part_at(al, bh, mulhi_at(al, bl, 65536), 65536), part_at(ah, bl, mulhi_at(al, bl, 65536), 65536)) : Bool}:
  over_unfold(U32.is_eq(ah, 0), U32.is_eq(bh, 0), ah, al, bh, bl)

def over(a: New.W64, b: New.W64) ->
  {New.W64.mul_ov.u(a, b) == Bool.not(Nat.is_lt(Nat.mul(Word.to_nat(64n, H.word(a)), Word.to_nat(64n, H.word(b))), L.pow2(64n))) : Bool}:
  match a b:
    case New.W64{+ah, +al} New.W64{+bh, +bl}:
      Equal.trans(Bool, New.W64.mul_ov.u(New.W64{ah, al}, New.W64{bh, bl}), high_pick(U32.is_eq(ah, 0), U32.is_eq(bh, 0), part_at(al, bh, mulhi_at(al, bl, 65536), 65536), part_at(ah, bl, mulhi_at(al, bl, 65536), 65536)),
        Bool.not(Nat.is_lt(Nat.mul(Word.to_nat(64n, H.word(New.W64{ah, al})), Word.to_nat(64n, H.word(New.W64{bh, bl}))), L.pow2(64n))),
        over_base(ah, al, bh, bl), over_halves(65536, {==}, ah, al, bh, bl))
