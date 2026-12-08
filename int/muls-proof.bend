import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ./div-proof.bend as Div
import ./mul-proof.bend as Mul
import ./narrow-proof.bend as Nar
import ./sign-proof.bend as S
import ./divs-proof.bend as D
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Signed multiplication overflow. The implementation multiplies with wrapping
# and divides the product back by b; it reports overflow when that quotient is
# not a, or for MIN * -1. In sign and magnitude, with h = 2^(width-1): the
# exact product has magnitude P = |a| * |b| and fits when P < h (positive) or
# P <= h (negative).

def lt_of_cmp(+a: Nat, +b: Nat, e: {Nat.cmp(a, b) == LT{} : Cmp}) -> N.lt(a, b):
  %Equal.sym(Cmp, Nat.cmp(a, b), LT{}, e) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def eq_of_cmp(+a: Nat, +b: Nat, e: {Nat.cmp(a, b) == EQ{} : Cmp}) -> {a == b : Nat}:
  N.eq_of_is_eq(a, b,
    (%Equal.sym(Cmp, Nat.cmp(a, b), EQ{}, e) : {Cmp.is_eq(_) == True{} : Bool}
      {==}))

def gt_of_cmp(+a: Nat, +b: Nat, e: {Nat.cmp(a, b) == GT{} : Cmp}) -> N.lt(b, a):
  Equal.trans(Bool, Nat.is_lt(b, a), Nat.is_gt(a, b), True{}, N.is_gt_eq_is_lt_sym(a, b),
    (%Equal.sym(Cmp, Nat.cmp(a, b), GT{}, e) : {Cmp.is_gt(_) == True{} : Bool}
      {==}))

def not_not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def gt_ne(+a: Nat, +b: Nat, +h: N.lt(b, a)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(b, a), False{}, N.is_eq_comm(a, b), D.ne_of_lt(b, a, h))

# x + y and y + z vanish mod m, so x and z agree mod m.
def modcancel(+x: Nat, +y: Nat, +z: Nat, +m: Nat,
  e1: {Nat.mod(Nat.add(x, y), m) == 0n : Nat}, e2: {Nat.mod(Nat.add(y, z), m) == 0n : Nat}) ->
  {Nat.mod(x, m) == Nat.mod(z, m) : Nat}:
  %N.add_zero(x) : {Nat.mod(_, m) == Nat.mod(z, m) : Nat}
  %e2 : {Nat.mod(Nat.add(x, _), m) == Nat.mod(z, m) : Nat}
  %Equal.sym(Nat, Nat.mod(Nat.add(x, Nat.mod(Nat.add(y, z), m)), m), Nat.mod(Nat.add(x, Nat.add(y, z)), m),
    L.mod_add_right(x, Nat.add(y, z), m)) : {_ == Nat.mod(z, m) : Nat}
  %N.add_assoc(x, y, z) : {Nat.mod(_, m) == Nat.mod(z, m) : Nat}
  %L.mod_add_left(Nat.add(x, y), z, m) : {_ == Nat.mod(z, m) : Nat}
  %Equal.sym(Nat, Nat.mod(Nat.add(x, y), m), 0n, e1) : {Nat.mod(Nat.add(_, z), m) == Nat.mod(z, m) : Nat}
  {==}

def rank_pos(+h: Nat, +r: Nat, +x: Nat, +z: Nat,
  er: {r == Nat.mod(Nat.add(h, x), Nat.double(h)) : Nat}, ex: {Nat.mod(x, Nat.double(h)) == Nat.mod(z, Nat.double(h)) : Nat}) ->
  {r == Nat.mod(Nat.add(h, z), Nat.double(h)) : Nat}:
  +m = Nat.double(h)
  Equal.trans(Nat, r, Nat.mod(Nat.add(h, x), m), Nat.mod(Nat.add(h, z), m), er,
    (%L.mod_add_right(h, x, m) : {_ == Nat.mod(Nat.add(h, z), m) : Nat}
      %L.mod_add_right(h, z, m) : {Nat.mod(Nat.add(h, Nat.mod(x, m)), m) == _ : Nat}
      %Equal.sym(Nat, Nat.mod(x, m), Nat.mod(z, m), ex) : {Nat.mod(Nat.add(h, _), m) == Nat.mod(Nat.add(h, Nat.mod(z, m)), m) : Nat}
      {==}))

def rank_neg(+h: Nat, +r: Nat, +x: Nat, +p: Nat,
  er: {r == Nat.mod(Nat.add(h, x), Nat.double(h)) : Nat}, ex: {Nat.mod(Nat.add(x, p), Nat.double(h)) == 0n : Nat},
  hh: N.lt(h, Nat.double(h))) ->
  {Nat.mod(Nat.add(r, p), Nat.double(h)) == h : Nat}:
  +m = Nat.double(h)
  %Equal.sym(Nat, r, Nat.mod(Nat.add(h, x), m), er) : {Nat.mod(Nat.add(_, p), m) == h : Nat}
  %Equal.sym(Nat, Nat.mod(Nat.add(Nat.mod(Nat.add(h, x), m), p), m), Nat.mod(Nat.add(Nat.add(h, x), p), m),
    L.mod_add_left(Nat.add(h, x), p, m)) : {_ == h : Nat}
  %N.add_assoc_sym(h, x, p) : {Nat.mod(_, m) == h : Nat}
  %L.mod_add_right(h, Nat.add(x, p), m) : {_ == h : Nat}
  %Equal.sym(Nat, Nat.mod(Nat.add(x, p), m), 0n, ex) : {Nat.mod(Nat.add(h, _), m) == h : Nat}
  %N.add_zero_sym(h) : {Nat.mod(_, m) == h : Nat}
  N.mod_eq_of_lt(h, m, hh)

# A rank below 2h has magnitude at most h.
def magle_c(c: Cmp, +r: Nat, +h: Nat, ec: {Nat.cmp(r, h) == c : Cmp}, hr: N.lt(r, Nat.double(h))) -> N.le(Laws.mag(r, h), h):
  match c:
    case LT{}:
      +lt = lt_of_cmp(r, h, ec)
      %Equal.sym(Nat, Nat.sub(r, h), 0n, N.sub_eq_zero_of_le(r, h, N.le_of_lt(r, h, lt))) : N.le(Nat.add(_, Nat.sub(h, r)), h)
      N.sub_le(h, r)
    case EQ{}:
      %Equal.sym(Nat, r, h, eq_of_cmp(r, h, ec)) : N.le(Laws.mag(_, h), h)
      %N.sub_self_sym(h) : N.le(Nat.add(_, _), h)
      N.zero_le(h)
    case GT{}:
      +gt = gt_of_cmp(r, h, ec)
      %Equal.sym(Nat, Nat.sub(h, r), 0n, N.sub_eq_zero_of_le(h, r, N.le_of_lt(h, r, gt))) : N.le(Nat.add(Nat.sub(r, h), _), h)
      %N.add_zero_sym(Nat.sub(r, h)) : N.le(_, h)
      N.le_of_lt(Nat.sub(r, h), h,
        N.lt_of_add_lt_add_right(Nat.sub(r, h), h, h,
          (%Equal.sym(Nat, Nat.add(Nat.sub(r, h), h), r, N.sub_add_cancel(r, h, N.le_of_lt(h, r, gt))) : N.lt(_, Nat.add(h, h))
            %N.double_eq_add(h) : N.lt(r, _)
            hr)))

def magle(+r: Nat, +h: Nat, hr: N.lt(r, Nat.double(h))) -> N.le(Laws.mag(r, h), h):
  magle_c(Nat.cmp(r, h), r, h, {==}, hr)

def lt_add_pos(+h: Nat, +m: Nat, pos: N.lt(0n, m)) -> N.lt(h, Nat.add(h, m)):
  %N.add_zero(h) : N.lt(_, Nat.add(h, m))
  N.add_lt_add_left(0n, m, h, pos)

def sub_lt_self(+h: Nat, +m: Nat, hm: N.le(m, h), pos: N.lt(0n, m)) -> N.lt(Nat.sub(h, m), h):
  %N.sub_add_cancel(h, m, hm) : N.lt(Nat.sub(h, m), _)
  lt_add_pos(Nat.sub(h, m), m, pos)

def lt_h_add(+h: Nat, +q: Nat, hq: N.lt(q, h)) -> N.lt(Nat.add(h, q), Nat.double(h)):
  %N.double_eq_add_sym(h) : N.lt(Nat.add(h, q), _)
  N.add_lt_add_left(q, h, h, hq)

# A quotient magnitude q below |a| gives a rank other than a's.
def neq_core(c: Bool, s: Bool, +q: Nat, +mx: Nat, +h: Nat, +hq: N.lt(q, mx), +hmx: N.le(mx, h),
  +pos: N.lt(0n, mx), +qh: N.lt(q, h), +hh: N.lt(0n, h)) ->
  {Nat.is_eq(Nat.mod(Laws.mag_rank(c, q, h), Nat.double(h)), Laws.mag_rank(s, mx, h)) == False{} : Bool}:
  match c s:
    case False{} False{}:
      %Equal.sym(Nat, Nat.mod(Nat.add(h, q), Nat.double(h)), Nat.add(h, q),
        N.mod_eq_of_lt(Nat.add(h, q), Nat.double(h), lt_h_add(h, q, qh))) : {Nat.is_eq(_, Nat.add(h, mx)) == False{} : Bool}
      %N.add_left_cancel_iff(h, q, mx) : {_ == False{} : Bool}
      D.ne_of_lt(q, mx, hq)
    case False{} True{}:
      %Equal.sym(Nat, Nat.mod(Nat.add(h, q), Nat.double(h)), Nat.add(h, q),
        N.mod_eq_of_lt(Nat.add(h, q), Nat.double(h), lt_h_add(h, q, qh))) : {Nat.is_eq(_, Nat.sub(h, mx)) == False{} : Bool}
      gt_ne(Nat.add(h, q), Nat.sub(h, mx),
        N.lt_of_lt_of_le(Nat.sub(h, mx), h, Nat.add(h, q), sub_lt_self(h, mx, hmx, pos), N.le_add_right(h, q)))
    case True{} False{}:
      %Equal.sym(Nat, Nat.mod(Nat.sub(h, q), Nat.double(h)), Nat.sub(h, q),
        N.mod_eq_of_lt(Nat.sub(h, q), Nat.double(h),
          N.lt_of_le_of_lt(Nat.sub(h, q), h, Nat.double(h), N.sub_le(h, q), D.lt_self_double(h, hh)))) :
        {Nat.is_eq(_, Nat.add(h, mx)) == False{} : Bool}
      D.ne_of_lt(Nat.sub(h, q), Nat.add(h, mx),
        N.lt_of_le_of_lt(Nat.sub(h, q), h, Nat.add(h, mx), N.sub_le(h, q), lt_add_pos(h, mx, pos)))
    case True{} True{}:
      %Equal.sym(Nat, Nat.mod(Nat.sub(h, q), Nat.double(h)), Nat.sub(h, q),
        N.mod_eq_of_lt(Nat.sub(h, q), Nat.double(h),
          N.lt_of_le_of_lt(Nat.sub(h, q), h, Nat.double(h), N.sub_le(h, q), D.lt_self_double(h, hh)))) :
        {Nat.is_eq(_, Nat.sub(h, mx)) == False{} : Bool}
      gt_ne(Nat.sub(h, q), Nat.sub(h, mx),
        N.lt_of_add_lt_add_right(Nat.sub(h, mx), Nat.sub(h, q), mx,
          (%Equal.sym(Nat, Nat.add(Nat.sub(h, mx), mx), h, N.sub_add_cancel(h, mx, hmx)) : N.lt(_, Nat.add(Nat.sub(h, q), mx))
            %N.sub_add_cancel(h, q, N.le_of_lt(q, h, qh)) : N.lt(_, Nat.add(Nat.sub(h, q), mx))
            N.add_lt_add_left(q, mx, Nat.sub(h, q), hq))))

def neq(c: Bool, s: Bool, +q: Nat, +mx: Nat, +h: Nat, +hq: N.lt(q, mx), +hmx: N.le(mx, h)) ->
  {Nat.is_eq(Nat.mod(Laws.mag_rank(c, q, h), Nat.double(h)), Laws.mag_rank(s, mx, h)) == False{} : Bool}:
  +qh = N.lt_of_lt_of_le(q, mx, h, hq, hmx)
  neq_core(c, s, q, mx, h, hq, hmx, N.lt_of_le_of_lt(0n, q, mx, N.zero_le(q), hq), qh,
    N.lt_of_le_of_lt(0n, q, h, N.zero_le(q), qh))

# Dividing a magnitude at most h by b gives less than a when a * b > h.
def quot_small(+m: Nat, +b: Nat, +mx: Nat, +h: Nat, hm: N.le(m, h), big: N.lt(h, Nat.mul(mx, b))) ->
  N.lt(Nat.div(m, b), mx):
  N.lt_of_mul_lt_mul_right(Nat.div(m, b), mx, b,
    N.lt_of_le_of_lt(Nat.mul(Nat.div(m, b), b), h, Nat.mul(mx, b),
      N.le_trans(Nat.mul(Nat.div(m, b), b), m, h, N.div_mul_le_self(m, b), hm), big))

# The quotient test of the implementation, as a rank.
def qof(+rr: Nat, s: Bool, +my: Nat, +h: Nat) -> Nat:
  Nat.mod(Laws.mag_rank(Bool.xor(Nat.is_lt(rr, h), s), Nat.div(Laws.mag(rr, h), my), h), Nat.double(h))

def pos_of_mul(mx: Nat, +b: Nat, h: N.lt(0n, Nat.mul(mx, b))) -> N.lt(0n, mx):
  match mx:
    case 0n:
      Empty.absurd(N.lt(0n, 0n), N.lt_irrefl(0n)(h))
    case 1n+j:
      {==}

# The flag is false once the quotient test passes and MIN * -1 is ruled out.
def flag_false(+z: Bool, +q: Nat, +r: Nat, +a: Bool, +b: Bool,
  eq: {q == r : Nat}, ea: {a == False{} : Bool}) ->
  {Bool.or(Bool.and(Bool.not(z), Bool.not(Nat.is_eq(q, r))), Bool.and(a, b)) == False{} : Bool}:
  %Equal.sym(Nat, q, r, eq) : {Bool.or(Bool.and(Bool.not(z), Bool.not(Nat.is_eq(_, r))), Bool.and(a, b)) == False{} : Bool}
  %N.is_eq_refl_sym(r) : {Bool.or(Bool.and(Bool.not(z), Bool.not(_)), Bool.and(a, b)) == False{} : Bool}
  %Equal.sym(Bool, a, False{}, ea) : {Bool.or(Bool.and(Bool.not(z), False{}), Bool.and(_, b)) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(Bool.not(z), False{}), False{}, D.and_false(Bool.not(z))) :
    {Bool.or(_, Bool.and(False{}, b)) == False{} : Bool}
  {==}

def flag_true(+q: Nat, +r: Nat, +m: Bool, e: {Nat.is_eq(q, r) == False{} : Bool}) ->
  {Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(q, r))), m) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(q, r), False{}, e) : {Bool.or(Bool.and(True{}, Bool.not(_)), m) == True{} : Bool}
  {==}

# Product fits: the quotient of the wrapped product by b is a again.
def pos_lt(+s: Bool, +h: Nat, +mx: Nat, +k: Nat, +rr: Nat, +hR: N.lt(Laws.mag_rank(s, mx, h), Nat.double(h)),
  er: {rr == Nat.mod(Nat.add(h, Nat.mul(mx, 1n+k)), Nat.double(h)) : Nat}, +lt: N.lt(Nat.mul(mx, 1n+k), h)) ->
  {qof(rr, s, 1n+k, h) == Laws.mag_rank(s, mx, h) : Nat}:
  +p = Nat.mul(mx, 1n+k)
  +err = Equal.trans(Nat, rr, Nat.mod(Nat.add(h, p), Nat.double(h)), Nat.add(h, p), er,
    N.mod_eq_of_lt(Nat.add(h, p), Nat.double(h), lt_h_add(h, p, lt)))
  %Equal.sym(Nat, rr, Nat.add(h, p), err) : {qof(_, s, 1n+k, h) == Laws.mag_rank(s, mx, h) : Nat}
  %Equal.sym(Bool, Nat.is_lt(Nat.add(h, p), h), False{}, N.not_lt_of_le(h, Nat.add(h, p), N.le_add_right(h, p))) :
    {Nat.mod(Laws.mag_rank(Bool.xor(_, s), Nat.div(Laws.mag(Nat.add(h, p), h), 1n+k), h), Nat.double(h)) == Laws.mag_rank(s, mx, h) : Nat}
  %Equal.sym(Nat, Laws.mag(Nat.add(h, p), h), p, D.mag_core(False{}, h, p, lt)) :
    {Nat.mod(Laws.mag_rank(s, Nat.div(_, 1n+k), h), Nat.double(h)) == Laws.mag_rank(s, mx, h) : Nat}
  %N.mul_div_cancel_sym(mx, k) : {Nat.mod(Laws.mag_rank(s, _, h), Nat.double(h)) == Laws.mag_rank(s, mx, h) : Nat}
  N.mod_eq_of_lt(Laws.mag_rank(s, mx, h), Nat.double(h), hR)

# An exact product equal to h with |a| = h forces |b| = 1.
def pos_eq_k(k: Nat, +h: Nat, ep: {Nat.mul(h, 1n+k) == h : Nat}, hh: N.lt(0n, h)) -> {Nat.is_eq(1n+k, 1n) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      +pos = N.lt_of_lt_of_le(0n, h, Nat.mul(h, 1n+j), hh, N.le_mul_of_pos_right(h, j))
      +big : N.lt(h, Nat.mul(h, 1n+(1n+j))) = (
        %N.mul_succ_sym(h, 1n+j) : N.lt(h, _)
        N.add_lt_add_right(0n, Nat.mul(h, 1n+j), h, pos)
      )
      Empty.absurd({Nat.is_eq(1n+(1n+j), 1n) == True{} : Bool},
        N.lt_irrefl(h)(
          (%ep : N.lt(h, _)
            big)))

def pos_eq_t(c: Cmp, +h: Nat, +mx: Nat, +k: Nat, +hmx: N.le(mx, h), +hh: N.lt(0n, h),
  ep: {Nat.mul(mx, 1n+k) == h : Nat}, ec: {Nat.cmp(mx, h) == c : Cmp}) ->
  {Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(Nat.mod(Nat.add(h, mx), Nat.double(h)), Nat.sub(h, mx)))),
    Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n))) == True{} : Bool}:
  match c:
    case LT{}:
      +lt = lt_of_cmp(mx, h, ec)
      +pos = pos_of_mul(mx, 1n+k, (%Equal.sym(Nat, Nat.mul(mx, 1n+k), h, ep) : N.lt(0n, _)
        hh))
      flag_true(Nat.mod(Nat.add(h, mx), Nat.double(h)), Nat.sub(h, mx), Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n)),
        (%Equal.sym(Nat, Nat.mod(Nat.add(h, mx), Nat.double(h)), Nat.add(h, mx),
          N.mod_eq_of_lt(Nat.add(h, mx), Nat.double(h), lt_h_add(h, mx, lt))) : {Nat.is_eq(_, Nat.sub(h, mx)) == False{} : Bool}
          gt_ne(Nat.add(h, mx), Nat.sub(h, mx),
            N.lt_of_le_of_lt(Nat.sub(h, mx), h, Nat.add(h, mx), N.sub_le(h, mx), lt_add_pos(h, mx, pos)))))
    case EQ{}:
      +e = eq_of_cmp(mx, h, ec)
      %Equal.sym(Nat, mx, h, e) :
        {Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(Nat.mod(Nat.add(h, _), Nat.double(h)), Nat.sub(h, _)))),
          Bool.and(Nat.is_eq(_, h), Nat.is_eq(1n+k, 1n))) == True{} : Bool}
      %N.double_eq_add(h) : {Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(Nat.mod(_, Nat.double(h)), Nat.sub(h, h)))),
          Bool.and(Nat.is_eq(h, h), Nat.is_eq(1n+k, 1n))) == True{} : Bool}
      %N.mod_self_sym(Nat.double(h)) : {Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(_, Nat.sub(h, h)))),
          Bool.and(Nat.is_eq(h, h), Nat.is_eq(1n+k, 1n))) == True{} : Bool}
      %N.sub_self_sym(h) : {Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(0n, _))),
          Bool.and(Nat.is_eq(h, h), Nat.is_eq(1n+k, 1n))) == True{} : Bool}
      %N.is_eq_refl_sym(h) : {Bool.or(False{}, Bool.and(_, Nat.is_eq(1n+k, 1n))) == True{} : Bool}
      pos_eq_k(k, h, (%e : {Nat.mul(_, 1n+k) == h : Nat}
        ep), hh)
    case GT{}:
      Empty.absurd({Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(Nat.mod(Nat.add(h, mx), Nat.double(h)), Nat.sub(h, mx)))),
        Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n))) == True{} : Bool},
        N.lt_irrefl(h)(N.lt_of_lt_of_le(h, mx, h, gt_of_cmp(mx, h, ec), hmx)))

def pos_eq(s: Bool, +h: Nat, +mx: Nat, +k: Nat, +hmx: N.le(mx, h), +hh: N.lt(0n, h), ep: {Nat.mul(mx, 1n+k) == h : Nat}) ->
  {Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(Nat.mod(Laws.mag_rank(Bool.not(s), mx, h), Nat.double(h)), Laws.mag_rank(s, mx, h)))),
    Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n))) == True{} : Bool}:
  match s:
    case False{}:
      +pos = pos_of_mul(mx, 1n+k, (%Equal.sym(Nat, Nat.mul(mx, 1n+k), h, ep) : N.lt(0n, _)
        hh))
      flag_true(Nat.mod(Nat.sub(h, mx), Nat.double(h)), Nat.add(h, mx), Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n)),
        (%Equal.sym(Nat, Nat.mod(Nat.sub(h, mx), Nat.double(h)), Nat.sub(h, mx),
          N.mod_eq_of_lt(Nat.sub(h, mx), Nat.double(h),
            N.lt_of_le_of_lt(Nat.sub(h, mx), h, Nat.double(h), N.sub_le(h, mx), D.lt_self_double(h, hh)))) :
          {Nat.is_eq(_, Nat.add(h, mx)) == False{} : Bool}
          D.ne_of_lt(Nat.sub(h, mx), Nat.add(h, mx),
            N.lt_of_le_of_lt(Nat.sub(h, mx), h, Nat.add(h, mx), N.sub_le(h, mx), lt_add_pos(h, mx, pos)))))
    case True{}:
      pos_eq_t(Nat.cmp(mx, h), h, mx, k, hmx, hh, ep, {==})

def pos_cmp(c: Cmp, +s: Bool, +h: Nat, +mx: Nat, +k: Nat, +rr: Nat, +hmx: N.le(mx, h),
  +hR: N.lt(Laws.mag_rank(s, mx, h), Nat.double(h)), +hh: N.lt(0n, h), +hrr: N.lt(rr, Nat.double(h)),
  +er: {rr == Nat.mod(Nat.add(h, Nat.mul(mx, 1n+k)), Nat.double(h)) : Nat}, ec: {Nat.cmp(Nat.mul(mx, 1n+k), h) == c : Cmp}) ->
  {Bool.or(Bool.and(Bool.not(Nat.is_eq(1n+k, 0n)), Bool.not(Nat.is_eq(qof(rr, s, 1n+k, h), Laws.mag_rank(s, mx, h)))),
    Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n))) == Nat.is_le(h, Nat.mul(mx, 1n+k)) : Bool}:
  match c:
    case LT{}:
      +p = Nat.mul(mx, 1n+k)
      +r = Laws.mag_rank(s, mx, h)
      +lt = lt_of_cmp(p, h, ec)
      Equal.trans(Bool,
        Bool.or(Bool.and(Bool.not(Nat.is_eq(1n+k, 0n)), Bool.not(Nat.is_eq(qof(rr, s, 1n+k, h), r))),
          Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n))), False{}, Nat.is_le(h, p),
        flag_false(Nat.is_eq(1n+k, 0n), qof(rr, s, 1n+k, h), r, Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n),
          pos_lt(s, h, mx, k, rr, hR, er, lt),
          D.ne_of_lt(mx, h, N.lt_of_le_of_lt(mx, p, h, N.le_mul_of_pos_right(mx, k), lt))),
        Equal.sym(Bool, Nat.is_le(h, p), False{}, N.not_le_of_lt(p, h, lt)))
    case EQ{}:
      +p = Nat.mul(mx, 1n+k)
      +r = Laws.mag_rank(s, mx, h)
      +ep = eq_of_cmp(p, h, ec)
      +e0 : {rr == 0n : Nat} = Equal.trans(Nat, rr, Nat.mod(Nat.add(h, p), Nat.double(h)), 0n, er,
        (%Equal.sym(Nat, p, h, ep) : {Nat.mod(Nat.add(h, _), Nat.double(h)) == 0n : Nat}
          %N.double_eq_add(h) : {Nat.mod(_, Nat.double(h)) == 0n : Nat}
          N.mod_self(Nat.double(h))))
      +eq : {qof(rr, s, 1n+k, h) == Nat.mod(Laws.mag_rank(Bool.not(s), mx, h), Nat.double(h)) : Nat} = (
        %Equal.sym(Nat, rr, 0n, e0) : {qof(_, s, 1n+k, h) == Nat.mod(Laws.mag_rank(Bool.not(s), mx, h), Nat.double(h)) : Nat}
        %Equal.sym(Bool, Nat.is_lt(0n, h), True{}, hh) :
          {Nat.mod(Laws.mag_rank(Bool.xor(_, s), Nat.div(Laws.mag(0n, h), 1n+k), h), Nat.double(h)) ==
            Nat.mod(Laws.mag_rank(Bool.not(s), mx, h), Nat.double(h)) : Nat}
        %N.sub_zero_sym(h) : {Nat.mod(Laws.mag_rank(Bool.not(s), Nat.div(Nat.add(Nat.sub(0n, h), _), 1n+k), h), Nat.double(h)) ==
            Nat.mod(Laws.mag_rank(Bool.not(s), mx, h), Nat.double(h)) : Nat}
        %ep : {Nat.mod(Laws.mag_rank(Bool.not(s), Nat.div(_, 1n+k), h), Nat.double(h)) ==
            Nat.mod(Laws.mag_rank(Bool.not(s), mx, h), Nat.double(h)) : Nat}
        %N.mul_div_cancel_sym(mx, k) : {Nat.mod(Laws.mag_rank(Bool.not(s), _, h), Nat.double(h)) ==
            Nat.mod(Laws.mag_rank(Bool.not(s), mx, h), Nat.double(h)) : Nat}
        {==}
      )
      Equal.trans(Bool,
        Bool.or(Bool.and(Bool.not(Nat.is_eq(1n+k, 0n)), Bool.not(Nat.is_eq(qof(rr, s, 1n+k, h), r))),
          Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n))), True{}, Nat.is_le(h, p),
        (%Equal.sym(Nat, qof(rr, s, 1n+k, h), Nat.mod(Laws.mag_rank(Bool.not(s), mx, h), Nat.double(h)), eq) :
          {Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(_, r))), Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n))) == True{} : Bool}
          pos_eq(s, h, mx, k, hmx, hh, ep)),
        Equal.sym(Bool, Nat.is_le(h, p), True{},
          (%Equal.sym(Nat, p, h, ep) : N.le(h, _)
            N.le_refl(h))))
    case GT{}:
      +p = Nat.mul(mx, 1n+k)
      +r = Laws.mag_rank(s, mx, h)
      +big = gt_of_cmp(p, h, ec)
      +q = Nat.div(Laws.mag(rr, h), 1n+k)
      Equal.trans(Bool,
        Bool.or(Bool.and(Bool.not(Nat.is_eq(1n+k, 0n)), Bool.not(Nat.is_eq(qof(rr, s, 1n+k, h), r))),
          Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n))), True{}, Nat.is_le(h, p),
        flag_true(qof(rr, s, 1n+k, h), r, Bool.and(Nat.is_eq(mx, h), Nat.is_eq(1n+k, 1n)),
          neq(Bool.xor(Nat.is_lt(rr, h), s), s, q, mx, h,
            quot_small(Laws.mag(rr, h), 1n+k, mx, h, magle(rr, h, hrr), big), hmx)),
        Equal.sym(Bool, Nat.is_le(h, p), True{}, N.le_of_lt(h, p, big)))

def pos_mul(s: Bool, +h: Nat, +mx: Nat, my: Nat, +rr: Nat, +hmx: N.le(mx, h),
  +hR: N.lt(Laws.mag_rank(s, mx, h), Nat.double(h)), +hh: N.lt(0n, h), +hrr: N.lt(rr, Nat.double(h)),
  +er: {rr == Nat.mod(Nat.add(h, Nat.mul(mx, my)), Nat.double(h)) : Nat}) ->
  {Bool.or(Bool.and(Bool.not(Nat.is_eq(my, 0n)), Bool.not(Nat.is_eq(qof(rr, s, my, h), Laws.mag_rank(s, mx, h)))),
    Bool.and(Nat.is_eq(mx, h), Nat.is_eq(my, 1n))) == Nat.is_le(h, Nat.mul(mx, my)) : Bool}:
  match my:
    case 0n:
      Equal.trans(Bool, Bool.and(Nat.is_eq(mx, h), False{}), False{}, Nat.is_le(h, Nat.mul(mx, 0n)),
        D.and_false(Nat.is_eq(mx, h)),
        (%N.mul_zero_sym(mx) : {False{} == Nat.is_le(h, _) : Bool}
          Equal.sym(Bool, Nat.is_le(h, 0n), False{}, N.not_le_of_lt(0n, h, hh))))
    case 1n+ +k:
      pos_cmp(Nat.cmp(Nat.mul(mx, 1n+k), h), s, h, mx, k, rr, hmx, hR, hh, hrr, er, {==})

# A negative product of magnitude p <= h wraps to rank h - p exactly.
def rr_neg_d(d: Nat, +h: Nat, +rr: Nat, +p: Nat, +hp: N.le(p, h), +hrr: N.lt(rr, Nat.double(h)),
  ed: {Nat.add(Nat.mul(Nat.double(h), d), h) == Nat.add(rr, p) : Nat}) -> {rr == Nat.sub(h, p) : Nat}:
  match d:
    case 0n:
      +eh : {Nat.add(rr, p) == h : Nat} = Equal.sym(Nat, h, Nat.add(rr, p),
        Equal.trans(Nat, h, Nat.add(Nat.mul(Nat.double(h), 0n), h), Nat.add(rr, p),
          (%N.mul_zero_sym(Nat.double(h)) : {h == Nat.add(_, h) : Nat}
            {==}), ed))
      %eh : {rr == Nat.sub(_, p) : Nat}
      N.add_sub_cancel_sym(rr, p)
    case 1n+ +e:
      +x = Nat.add(rr, p)
      +m = Nat.double(h)
      +lt1 = N.lt_of_lt_of_le(x, Nat.add(m, p), Nat.add(m, h), N.add_lt_add_right(rr, m, p, hrr), N.add_le_add_left(p, h, m, hp))
      +le2 = N.add_le_add_right(m, Nat.mul(m, 1n+e), h, N.le_mul_of_pos_right(m, e))
      Empty.absurd({rr == Nat.sub(h, p) : Nat},
        N.lt_irrefl(x)(
          (%ed : N.lt(x, _)
            N.lt_of_lt_of_le(x, Nat.add(m, h), Nat.add(Nat.mul(m, 1n+e), h), lt1, le2))))

def rr_neg(+h: Nat, +rr: Nat, +p: Nat, +hp: N.le(p, h), +hrr: N.lt(rr, Nat.double(h)),
  er: {Nat.mod(Nat.add(rr, p), Nat.double(h)) == h : Nat}) -> {rr == Nat.sub(h, p) : Nat}:
  +t = Nat.add(rr, p)
  +m = Nat.double(h)
  rr_neg_d(Nat.div(t, m), h, rr, p, hp, hrr,
    (%er : {Nat.add(Nat.mul(m, Nat.div(t, m)), _) == t : Nat}
      N.div_add_mod(t, m)))

def mag_rank0(s: Bool, +h: Nat) -> {Laws.mag_rank(s, 0n, h) == h : Nat}:
  match s:
    case False{}:
      N.add_zero(h)
    case True{}:
      N.sub_zero(h)

# Small negative products: the quotient test passes.
def neg_le(mx: Nat, +s: Bool, +h: Nat, +k: Nat, +rr: Nat, +hR: N.lt(Laws.mag_rank(s, mx, h), Nat.double(h)),
  +hh: N.lt(0n, h), err: {rr == Nat.sub(h, Nat.mul(mx, 1n+k)) : Nat}, +hp: N.le(Nat.mul(mx, 1n+k), h)) ->
  {Nat.is_eq(qof(rr, Bool.not(s), 1n+k, h), Laws.mag_rank(s, mx, h)) == True{} : Bool}:
  match mx:
    case 0n:
      +eh : {rr == h : Nat} = Equal.trans(Nat, rr, Nat.sub(h, 0n), h, err, N.sub_zero(h))
      +eq1 : {qof(rr, Bool.not(s), 1n+k, h) == Nat.mod(Nat.add(h, 0n), Nat.double(h)) : Nat} = (
        %Equal.sym(Nat, rr, h, eh) : {qof(_, Bool.not(s), 1n+k, h) == Nat.mod(Nat.add(h, 0n), Nat.double(h)) : Nat}
        %Equal.sym(Bool, Nat.is_lt(h, h), False{}, N.not_lt_of_le(h, h, N.le_refl(h))) :
          {Nat.mod(Laws.mag_rank(Bool.xor(_, Bool.not(s)), Nat.div(Laws.mag(h, h), 1n+k), h), Nat.double(h)) ==
            Nat.mod(Nat.add(h, 0n), Nat.double(h)) : Nat}
        %N.sub_self_sym(h) : {Nat.mod(Laws.mag_rank(Bool.not(s), Nat.div(Nat.add(_, _), 1n+k), h), Nat.double(h)) ==
            Nat.mod(Nat.add(h, 0n), Nat.double(h)) : Nat}
        D.zero_q(Bool.not(s), h)
      )
      +eq2 : {Laws.mag_rank(s, 0n, h) == Nat.mod(Nat.add(h, 0n), Nat.double(h)) : Nat} = (
        %Equal.sym(Nat, Laws.mag_rank(s, 0n, h), h, mag_rank0(s, h)) : {_ == Nat.mod(Nat.add(h, 0n), Nat.double(h)) : Nat}
        %N.add_zero_sym(h) : {h == Nat.mod(_, Nat.double(h)) : Nat}
        Equal.sym(Nat, Nat.mod(h, Nat.double(h)), h, N.mod_eq_of_lt(h, Nat.double(h), D.lt_self_double(h, hh)))
      )
      %Equal.trans(Nat, Laws.mag_rank(s, 0n, h), Nat.mod(Nat.add(h, 0n), Nat.double(h)), qof(rr, Bool.not(s), 1n+k, h), eq2,
        Equal.sym(Nat, qof(rr, Bool.not(s), 1n+k, h), Nat.mod(Nat.add(h, 0n), Nat.double(h)), eq1)) :
        {Nat.is_eq(_, Laws.mag_rank(s, 0n, h)) == True{} : Bool}
      N.is_eq_refl(Laws.mag_rank(s, 0n, h))
    case 1n+ +j:
      +p = Nat.mul(1n+j, 1n+k)
      +pos : N.lt(0n, p) = {==}
      +lt = sub_lt_self(h, p, hp, pos)
      +r = Laws.mag_rank(s, 1n+j, h)
      +em : {Laws.mag(Nat.sub(h, p), h) == p : Nat} = (
        %Equal.sym(Nat, Nat.sub(Nat.sub(h, p), h), 0n, N.sub_eq_zero_of_le(Nat.sub(h, p), h, N.sub_le(h, p))) :
          {Nat.add(_, Nat.sub(h, Nat.sub(h, p))) == p : Nat}
        N.sub_sub_self(h, p, hp)
      )
      +eq : {qof(rr, Bool.not(s), 1n+k, h) == r : Nat} = (
        %Equal.sym(Nat, rr, Nat.sub(h, p), err) : {qof(_, Bool.not(s), 1n+k, h) == r : Nat}
        %Equal.sym(Bool, Nat.is_lt(Nat.sub(h, p), h), True{}, lt) :
          {Nat.mod(Laws.mag_rank(Bool.xor(_, Bool.not(s)), Nat.div(Laws.mag(Nat.sub(h, p), h), 1n+k), h), Nat.double(h)) == r : Nat}
        %Equal.sym(Nat, Laws.mag(Nat.sub(h, p), h), p, em) :
          {Nat.mod(Laws.mag_rank(Bool.not(Bool.not(s)), Nat.div(_, 1n+k), h), Nat.double(h)) == r : Nat}
        %N.mul_div_cancel_sym(1n+j, k) : {Nat.mod(Laws.mag_rank(Bool.not(Bool.not(s)), _, h), Nat.double(h)) == r : Nat}
        %Equal.sym(Bool, Bool.not(Bool.not(s)), s, not_not(s)) : {Nat.mod(Laws.mag_rank(_, 1n+j, h), Nat.double(h)) == r : Nat}
        N.mod_eq_of_lt(r, Nat.double(h), hR)
      )
      %Equal.sym(Nat, qof(rr, Bool.not(s), 1n+k, h), r, eq) : {Nat.is_eq(_, r) == True{} : Bool}
      N.is_eq_refl(r)

def neg_fits(+q: Nat, +r: Nat, e: {Nat.is_eq(q, r) == True{} : Bool}) ->
  {Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(q, r))), False{}) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(q, r), True{}, e) : {Bool.or(Bool.and(True{}, Bool.not(_)), False{}) == False{} : Bool}
  {==}

def neg_cmp(c: Cmp, +s: Bool, +h: Nat, +mx: Nat, +k: Nat, +rr: Nat, +hmx: N.le(mx, h),
  +hR: N.lt(Laws.mag_rank(s, mx, h), Nat.double(h)), +hh: N.lt(0n, h), +hrr: N.lt(rr, Nat.double(h)),
  +er: {Nat.mod(Nat.add(rr, Nat.mul(mx, 1n+k)), Nat.double(h)) == h : Nat}, ec: {Nat.cmp(Nat.mul(mx, 1n+k), h) == c : Cmp}) ->
  {Bool.or(Bool.and(Bool.not(Nat.is_eq(1n+k, 0n)), Bool.not(Nat.is_eq(qof(rr, Bool.not(s), 1n+k, h), Laws.mag_rank(s, mx, h)))),
    False{}) == Nat.is_lt(h, Nat.mul(mx, 1n+k)) : Bool}:
  match c:
    case LT{}:
      +p = Nat.mul(mx, 1n+k)
      +r = Laws.mag_rank(s, mx, h)
      +le = N.le_of_lt(p, h, lt_of_cmp(p, h, ec))
      Equal.trans(Bool, Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(qof(rr, Bool.not(s), 1n+k, h), r))), False{}),
        False{}, Nat.is_lt(h, p),
        neg_fits(qof(rr, Bool.not(s), 1n+k, h), r, neg_le(mx, s, h, k, rr, hR, hh, rr_neg(h, rr, p, le, hrr, er), le)),
        Equal.sym(Bool, Nat.is_lt(h, p), False{}, N.not_lt_of_le(p, h, le)))
    case EQ{}:
      +p = Nat.mul(mx, 1n+k)
      +r = Laws.mag_rank(s, mx, h)
      +le : N.le(p, h) = (
        %Equal.sym(Nat, p, h, eq_of_cmp(p, h, ec)) : N.le(_, h)
        N.le_refl(h)
      )
      Equal.trans(Bool, Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(qof(rr, Bool.not(s), 1n+k, h), r))), False{}),
        False{}, Nat.is_lt(h, p),
        neg_fits(qof(rr, Bool.not(s), 1n+k, h), r, neg_le(mx, s, h, k, rr, hR, hh, rr_neg(h, rr, p, le, hrr, er), le)),
        Equal.sym(Bool, Nat.is_lt(h, p), False{}, N.not_lt_of_le(p, h, le)))
    case GT{}:
      +p = Nat.mul(mx, 1n+k)
      +r = Laws.mag_rank(s, mx, h)
      +big = gt_of_cmp(p, h, ec)
      +q = Nat.div(Laws.mag(rr, h), 1n+k)
      Equal.trans(Bool, Bool.or(Bool.and(True{}, Bool.not(Nat.is_eq(qof(rr, Bool.not(s), 1n+k, h), r))), False{}),
        True{}, Nat.is_lt(h, p),
        flag_true(qof(rr, Bool.not(s), 1n+k, h), r, False{},
          neq(Bool.xor(Nat.is_lt(rr, h), Bool.not(s)), s, q, mx, h,
            quot_small(Laws.mag(rr, h), 1n+k, mx, h, magle(rr, h, hrr), big), hmx)),
        Equal.sym(Bool, Nat.is_lt(h, p), True{}, big))

def neg_mul(+s: Bool, +h: Nat, +mx: Nat, my: Nat, +rr: Nat, +hmx: N.le(mx, h),
  +hR: N.lt(Laws.mag_rank(s, mx, h), Nat.double(h)), +hh: N.lt(0n, h), +hrr: N.lt(rr, Nat.double(h)),
  +er: {Nat.mod(Nat.add(rr, Nat.mul(mx, my)), Nat.double(h)) == h : Nat}) ->
  {Bool.or(Bool.and(Bool.not(Nat.is_eq(my, 0n)), Bool.not(Nat.is_eq(qof(rr, Bool.not(s), my, h), Laws.mag_rank(s, mx, h)))),
    False{}) == Nat.is_lt(h, Nat.mul(mx, my)) : Bool}:
  match my:
    case 0n:
      %N.mul_zero_sym(mx) : {False{} == Nat.is_lt(h, _) : Bool}
      Equal.sym(Bool, Nat.is_lt(h, 0n), False{}, N.not_lt_of_le(0n, h, N.zero_le(h)))
    case 1n+ +k:
      neg_cmp(Nat.cmp(Nat.mul(mx, 1n+k), h), s, h, mx, k, rr, hmx, hR, hh, hrr, er, {==})
