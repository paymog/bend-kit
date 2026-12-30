import Base
import bend-mathlib@0.8.0.0/nat.bend as N

# Schoolbook multiplication over Nat. m is the digit base (2^16, then 2^32),
# and every constant stays a variable so that the checker never unfolds it.

# x + u + (v + (q + z)), regrouped around u + q.
def group(+x: Nat, +u: Nat, +v: Nat, +q: Nat, +z: Nat) ->
  {Nat.add(Nat.add(x, u), Nat.add(v, Nat.add(q, z))) == Nat.add(x, Nat.add(Nat.add(u, q), Nat.add(v, z))) : Nat}:
  %N.add_left_comm(q, v, z) : {Nat.add(Nat.add(x, u), _) == Nat.add(x, Nat.add(Nat.add(u, q), Nat.add(v, z))) : Nat}
  %N.add_assoc_sym(u, q, Nat.add(v, z)) : {Nat.add(Nat.add(x, u), Nat.add(q, Nat.add(v, z))) == Nat.add(x, _) : Nat}
  N.add_assoc(x, u, Nat.add(q, Nat.add(v, z)))

def shift(+a: Nat, +r: Nat, +v: Nat, +z: Nat) ->
  {Nat.add(Nat.add(a, r), Nat.add(v, z)) == Nat.add(a, Nat.add(Nat.add(v, r), z)) : Nat}:
  %N.add_assoc_sym(v, r, z) : {Nat.add(Nat.add(a, r), Nat.add(v, z)) == Nat.add(a, _) : Nat}
  %N.add_left_comm(r, v, z) : {Nat.add(Nat.add(a, r), Nat.add(v, z)) == Nat.add(a, _) : Nat}
  N.add_assoc(a, r, Nat.add(v, z))

def collect(+x: Nat, +a: Nat, +b: Nat, +s: Nat, +z: Nat) ->
  {Nat.add(x, Nat.add(a, Nat.add(Nat.add(b, s), z))) == Nat.add(Nat.add(Nat.add(x, a), b), Nat.add(s, z)) : Nat}:
  %N.add_assoc_sym(b, s, z) : {Nat.add(x, Nat.add(a, _)) == Nat.add(Nat.add(Nat.add(x, a), b), Nat.add(s, z)) : Nat}
  %N.add_assoc_sym(Nat.add(x, a), b, Nat.add(s, z)) : {Nat.add(x, Nat.add(a, Nat.add(b, Nat.add(s, z)))) == _ : Nat}
  N.add_assoc_sym(x, a, Nat.add(b, Nat.add(s, z)))

# Two carries move up: u + q = c1 + r and v + r = c2 + s.
def carries(+x: Nat, +u: Nat, +v: Nat, +q: Nat, +z: Nat, +c1: Nat, +r: Nat, +c2: Nat, +s: Nat,
  e1: {Nat.add(u, q) == Nat.add(c1, r) : Nat}, e2: {Nat.add(v, r) == Nat.add(c2, s) : Nat}) ->
  {Nat.add(Nat.add(x, u), Nat.add(v, Nat.add(q, z))) == Nat.add(Nat.add(Nat.add(x, c1), c2), Nat.add(s, z)) : Nat}:
  +end = Nat.add(Nat.add(Nat.add(x, c1), c2), Nat.add(s, z))
  Equal.trans(Nat, Nat.add(Nat.add(x, u), Nat.add(v, Nat.add(q, z))), Nat.add(x, Nat.add(Nat.add(u, q), Nat.add(v, z))), end,
    group(x, u, v, q, z),
    (%Equal.sym(Nat, Nat.add(u, q), Nat.add(c1, r), e1) : {Nat.add(x, Nat.add(_, Nat.add(v, z))) == end : Nat}
    %Equal.sym(Nat, Nat.add(Nat.add(c1, r), Nat.add(v, z)), Nat.add(c1, Nat.add(Nat.add(v, r), z)), shift(c1, r, v, z)) :
      {Nat.add(x, _) == end : Nat}
    %Equal.sym(Nat, Nat.add(v, r), Nat.add(c2, s), e2) : {Nat.add(x, Nat.add(c1, Nat.add(_, z))) == end : Nat}
    collect(x, c1, c2, s, z)))

# (x1*m + x0) * (y1*m + y0), by columns.
def foil(+m: Nat, +x1: Nat, +x0: Nat, +y1: Nat, +y0: Nat) ->
  {Nat.mul(Nat.add(Nat.mul(x1, m), x0), Nat.add(Nat.mul(y1, m), y0)) ==
    Nat.add(Nat.add(Nat.mul(Nat.mul(x1, y1), Nat.mul(m, m)), Nat.mul(Nat.mul(x1, y0), m)), Nat.add(Nat.mul(Nat.mul(x0, y1), m), Nat.mul(x0, y0))) : Nat}:
  +p = Nat.mul(x1, m)
  +r = Nat.mul(y1, m)
  +end = Nat.add(Nat.add(Nat.mul(Nat.mul(x1, y1), Nat.mul(m, m)), Nat.mul(Nat.mul(x1, y0), m)), Nat.add(Nat.mul(Nat.mul(x0, y1), m), Nat.mul(x0, y0)))
  %N.add_mul_sym(p, x0, Nat.add(r, y0)) : {_ == end : Nat}
  %N.mul_add_sym(p, r, y0) : {Nat.add(_, Nat.mul(x0, Nat.add(r, y0))) == end : Nat}
  %N.mul_add_sym(x0, r, y0) : {Nat.add(Nat.add(Nat.mul(p, r), Nat.mul(p, y0)), _) == end : Nat}
  %N.mul_mul_mul_comm(x1, y1, m, m) : {Nat.add(Nat.add(_, Nat.mul(p, y0)), Nat.add(Nat.mul(x0, r), Nat.mul(x0, y0))) == end : Nat}
  %N.mul_right_comm(x1, y0, m) : {Nat.add(Nat.add(Nat.mul(Nat.mul(x1, y1), Nat.mul(m, m)), _), Nat.add(Nat.mul(x0, r), Nat.mul(x0, y0))) == end : Nat}
  %N.mul_assoc(x0, y1, m) :
    {Nat.add(Nat.add(Nat.mul(Nat.mul(x1, y1), Nat.mul(m, m)), Nat.mul(Nat.mul(x1, y0), m)), Nat.add(_, Nat.mul(x0, y0))) == end : Nat}
  {==}

# A column a + b = q*m + r, times the base.
def column(+m: Nat, +a: Nat, +b: Nat, +q: Nat, +r: Nat, e: {Nat.add(Nat.mul(q, m), r) == Nat.add(a, b) : Nat}) ->
  {Nat.add(Nat.mul(a, m), Nat.mul(b, m)) == Nat.add(Nat.mul(q, Nat.mul(m, m)), Nat.mul(r, m)) : Nat}:
  %N.add_mul(a, b, m) : {_ == Nat.add(Nat.mul(q, Nat.mul(m, m)), Nat.mul(r, m)) : Nat}
  %e : {Nat.mul(_, m) == Nat.add(Nat.mul(q, Nat.mul(m, m)), Nat.mul(r, m)) : Nat}
  %N.mul_assoc(q, m, m) : {Nat.mul(Nat.add(Nat.mul(q, m), r), m) == Nat.add(_, Nat.mul(r, m)) : Nat}
  N.add_mul(Nat.mul(q, m), r, m)

# The full product of two two-digit numbers, given the digit-wise divisions.
def school(+m: Nat, +x1: Nat, +x0: Nat, +y1: Nat, +y0: Nat, +q0: Nat, +r0: Nat, +q1: Nat, +r1: Nat, +q2: Nat, +r2: Nat,
  e0: {Nat.add(Nat.mul(q0, m), r0) == Nat.mul(x0, y0) : Nat},
  e1: {Nat.add(Nat.mul(q1, m), r1) == Nat.add(Nat.mul(x1, y0), q0) : Nat},
  e2: {Nat.add(Nat.mul(q2, m), r2) == Nat.add(Nat.mul(x0, y1), r1) : Nat}) ->
  {Nat.mul(Nat.add(Nat.mul(x1, m), x0), Nat.add(Nat.mul(y1, m), y0)) ==
    Nat.add(Nat.mul(Nat.add(Nat.add(Nat.mul(x1, y1), q1), q2), Nat.mul(m, m)), Nat.add(Nat.mul(r2, m), r0)) : Nat}:
  +mm = Nat.mul(m, m)
  +end = Nat.add(Nat.mul(Nat.add(Nat.add(Nat.mul(x1, y1), q1), q2), mm), Nat.add(Nat.mul(r2, m), r0))
  Equal.trans(Nat, Nat.mul(Nat.add(Nat.mul(x1, m), x0), Nat.add(Nat.mul(y1, m), y0)),
    Nat.add(Nat.add(Nat.mul(Nat.mul(x1, y1), mm), Nat.mul(Nat.mul(x1, y0), m)), Nat.add(Nat.mul(Nat.mul(x0, y1), m), Nat.mul(x0, y0))), end,
    foil(m, x1, x0, y1, y0),
    (%e0 : {Nat.add(Nat.add(Nat.mul(Nat.mul(x1, y1), mm), Nat.mul(Nat.mul(x1, y0), m)), Nat.add(Nat.mul(Nat.mul(x0, y1), m), _)) == end : Nat}
    %N.add_mul_sym(Nat.add(Nat.mul(x1, y1), q1), q2, mm) :
      {Nat.add(Nat.add(Nat.mul(Nat.mul(x1, y1), mm), Nat.mul(Nat.mul(x1, y0), m)), Nat.add(Nat.mul(Nat.mul(x0, y1), m), Nat.add(Nat.mul(q0, m), r0))) ==
        Nat.add(_, Nat.add(Nat.mul(r2, m), r0)) : Nat}
    %N.add_mul_sym(Nat.mul(x1, y1), q1, mm) :
      {Nat.add(Nat.add(Nat.mul(Nat.mul(x1, y1), mm), Nat.mul(Nat.mul(x1, y0), m)), Nat.add(Nat.mul(Nat.mul(x0, y1), m), Nat.add(Nat.mul(q0, m), r0))) ==
        Nat.add(Nat.add(_, Nat.mul(q2, mm)), Nat.add(Nat.mul(r2, m), r0)) : Nat}
    carries(Nat.mul(Nat.mul(x1, y1), mm), Nat.mul(Nat.mul(x1, y0), m), Nat.mul(Nat.mul(x0, y1), m), Nat.mul(q0, m), r0,
      Nat.mul(q1, mm), Nat.mul(r1, m), Nat.mul(q2, mm), Nat.mul(r2, m),
      column(m, Nat.mul(x1, y0), q0, q1, r1, e1), column(m, Nat.mul(x0, y1), r1, q2, r2, e2))))

# Bounds
# ------

def mod_small(+a: Nat, m: Nat, h: N.lt(0n, m)) -> N.lt(Nat.mod(a, m), m):
  match m:
    case 0n:
      Empty.absurd(N.lt(Nat.mod(a, 0n), 0n), N.lt_zero(0n)(h))
    case 1n+k:
      N.mod_lt(a, k)

# x*y + c stays below m*m for digits x, y and c.
def digits_fit(+m: Nat, +x: Nat, +y: Nat, +c: Nat, hx: N.lt(x, m), hy: N.lt(y, m), hc: N.lt(c, m)) ->
  N.lt(Nat.add(Nat.mul(x, y), c), Nat.mul(m, m)):
  N.lt_of_lt_of_le(Nat.add(Nat.mul(x, y), c), Nat.add(Nat.mul(x, y), m), Nat.mul(m, m),
    N.add_lt_add_left(c, m, Nat.mul(x, y), hc),
    N.le_trans(Nat.add(Nat.mul(x, y), m), Nat.add(Nat.mul(m, x), m), Nat.mul(m, m),
      N.add_le_add_right(Nat.mul(x, y), Nat.mul(m, x), m,
        (%N.mul_comm(x, m) : N.le(Nat.mul(x, y), _)
          N.mul_le_mul_left(y, m, x, N.le_of_lt(y, m, hy)))),
      (%N.mul_succ(m, x) : N.le(_, Nat.mul(m, m))
        N.mul_le_mul_left(1n+x, m, m, N.succ_le_of_lt(x, m, hx)))))

def quotient_small(+a: Nat, +m: Nat, h: N.lt(a, Nat.mul(m, m))) -> N.lt(Nat.div(a, m), m):
  N.lt_of_mul_lt_mul_right(Nat.div(a, m), m, m,
    N.lt_of_le_of_lt(Nat.mul(Nat.div(a, m), m), a, Nat.mul(m, m), N.div_mul_le_self(a, m), h))

def split(+a: Nat, +m: Nat) -> {Nat.add(Nat.mul(Nat.div(a, m), m), Nat.mod(a, m)) == a : Nat}:
  %N.mul_comm(m, Nat.div(a, m)) : {Nat.add(_, Nat.mod(a, m)) == a : Nat}
  N.div_add_mod(a, m)

def digit_lt(+r: Nat, +s: Nat, +d: Nat, +m: Nat, hr: N.lt(r, d), hs: N.lt(s, m)) -> N.lt(Nat.add(Nat.mul(r, m), s), Nat.mul(d, m)):
  N.lt_of_lt_of_le(Nat.add(Nat.mul(r, m), s), Nat.add(Nat.mul(r, m), m), Nat.mul(d, m),
    N.add_lt_add_left(s, m, Nat.mul(r, m), hs),
    (%N.add_comm(m, Nat.mul(r, m)) : N.le(_, Nat.mul(d, m))
      N.mul_le_mul_right(1n+r, d, m, N.succ_le_of_lt(r, d, hr))))
