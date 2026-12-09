import Base
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def offset(+row: U32, +c: U32) -> U32:
  ((row * 128) + c : U32)

def flat(+k: Nat, +row: Nat, +col: Nat) -> Nat:
  Nat.add(Nat.mul(k, row), col)

def flat.lt(+k: Nat, +row: Nat, +col: Nat, +cap: Nat, r: N.lt(row, cap), c: N.lt(col, k)) -> N.lt(flat(k, row, col), Nat.mul(k, cap)):
  +base = Nat.mul(k, row)
  N.lt_of_lt_of_le(flat(k, row, col), Nat.add(base, k), Nat.mul(k, cap), N.add_lt_add_left(col, k, base, c),
    (%N.mul_succ(k, row) : N.le(_, Nat.mul(k, cap)); N.mul_le_mul_left(1n+row, cap, k, N.succ_le_of_lt(row, cap, r))))

def scale(+d: Nat) -> {Nat.mul(128n, L.pow2(d)) == L.pow2(Nat.add(d, 7n)) : Nat}:
  Equal.trans(Nat, Nat.mul(128n, L.pow2(d)), L.pow2(Nat.add(7n, d)), L.pow2(Nat.add(d, 7n)),
    Equal.sym(Nat, L.pow2(Nat.add(7n, d)), Nat.mul(L.pow2(7n), L.pow2(d)), F.pow2_add(7n, d)),
    Equal.cong(Nat, Nat, L.pow2, Nat.add(7n, d), Nat.add(d, 7n), N.add_comm(7n, d)))

def flat.fit(+row: U32, +c: U32, +d: Nat, hr: N.lt(U32.to_nat(row), L.pow2(d)), hc: N.lt(U32.to_nat(c), 128n)) ->
    N.lt(flat(128n, U32.to_nat(row), U32.to_nat(c)), L.pow2(Nat.add(d, 7n))):
  %scale(d) : N.lt(flat(128n, U32.to_nat(row), U32.to_nat(c)), _)
  flat.lt(128n, U32.to_nat(row), U32.to_nat(c), L.pow2(d), hr, hc)

# Keep the stride abstract during word arithmetic so normalization does not expand the product.
def offset.exact.raw(+row: U32, +c: U32, +stride: U32,
    +fit: N.lt(Nat.add(Nat.mul(U32.to_nat(row), U32.to_nat(stride)), U32.to_nat(c)), L.pow2(32n))) ->
    {U32.to_nat(((row * stride) + c : U32)) == Nat.add(Nat.mul(U32.to_nat(row), U32.to_nat(stride)), U32.to_nat(c)) : Nat}:
  +m = Nat.mul(U32.to_nat(row), U32.to_nat(stride))
  +p = (row * stride : U32)
  +q = Nat.add(m, U32.to_nat(c))
  +mul = L.u32_mul_nat(row, stride, N.lt_of_le_of_lt(m, q, L.pow2(32n), N.le_add_right(m, U32.to_nat(c)), fit))
  +sum = L.u32_add_nat(p, c,
    (%Equal.sym(Nat, U32.to_nat(p), m, mul) : N.lt(Nat.add(_, U32.to_nat(c)), L.pow2(32n)); fit))
  Equal.trans(Nat, U32.to_nat((p + c : U32)), Nat.add(U32.to_nat(p), U32.to_nat(c)), q, sum,
    Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(c)), U32.to_nat(p), m, mul))

def flat.comm(+k: Nat, +r: Nat, +v: Nat) -> {flat(k, r, v) == flat(r, k, v) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.add(x, v), Nat.mul(k, r), Nat.mul(r, k), N.mul_comm(k, r))

def flat.swap.fit(+k: Nat, +r: Nat, +v: Nat, +limit: Nat, fit: N.lt(flat(k, r, v), limit)) -> N.lt(flat(r, k, v), limit):
  %flat.comm(k, r, v) : N.lt(_, limit)
  fit

def offset.exact.by(+row: U32, +c: U32, +stride: U32,
    fit: N.lt(flat(U32.to_nat(stride), U32.to_nat(row), U32.to_nat(c)), L.pow2(32n))) ->
    {U32.to_nat(((row * stride) + c : U32)) == flat(U32.to_nat(stride), U32.to_nat(row), U32.to_nat(c)) : Nat}:
  +r = U32.to_nat(row)
  +k = U32.to_nat(stride)
  +v = U32.to_nat(c)
  %flat.comm(r, k, v) : {U32.to_nat(((row * stride) + c : U32)) == _ : Nat}
  offset.exact.raw(row, c, stride, flat.swap.fit(k, r, v, L.pow2(32n), fit))

def nat.fit(+row: U32, +c: U32, +d: Nat, hd: N.lt(Nat.add(d, 7n), 32n),
    hr: N.lt(U32.to_nat(row), L.pow2(d)), hc: N.lt(U32.to_nat(c), 128n)) -> N.lt(flat(128n, U32.to_nat(row), U32.to_nat(c)), L.pow2(32n)):
  N.lt_trans(flat(128n, U32.to_nat(row), U32.to_nat(c)), L.pow2(Nat.add(d, 7n)), L.pow2(32n),
    flat.fit(row, c, d, hr, hc), F.pow2_lt(Nat.add(d, 7n), 32n, hd))

def transfer(+x: Nat, +y: Nat, +bound: Nat, eq: {x == y : Nat}, good: N.lt(y, bound)) -> N.lt(x, bound):
  %Equal.sym(Nat, x, y, eq) : N.lt(_, bound)
  good

def offset.fit(+row: U32, +c: U32, +d: Nat, hd: N.lt(Nat.add(d, 7n), 32n),
    +hr: N.lt(U32.to_nat(row), L.pow2(d)), +hc: N.lt(U32.to_nat(c), 128n)) -> N.lt(U32.to_nat(offset(row, c)), L.pow2(Nat.add(d, 7n))):
  transfer(U32.to_nat(offset(row, c)), flat(128n, U32.to_nat(row), U32.to_nat(c)), L.pow2(Nat.add(d, 7n)),
    offset.exact.by(row, c, 128, nat.fit(row, c, d, hd, hr, hc)), flat.fit(row, c, d, hr, hc))

def flat.row(+row: Nat, +col: Nat, +w: Nat, h: N.lt(col, 1n+w)) -> {Nat.div(flat(1n+w, row, col), 1n+w) == row : Nat}:
  +k : Nat = 1n+w
  %N.add_comm(col, Nat.mul(k, row)) : {Nat.div(_, k) == row : Nat}
  Equal.trans(Nat, Nat.div(Nat.add(col, Nat.mul(k, row)), k), Nat.add(Nat.div(col, k), row), row,
    N.add_mul_div_left(col, row, w),
    Equal.cong(Nat, Nat, x => Nat.add(x, row), Nat.div(col, k), 0n, N.div_eq_zero_of_le(col, w, N.le_of_lt_succ(col, w, h))))

def flat.split(+a: Nat, +c: Nat, +z: Nat, +b: Nat, +w: Nat, ci: N.lt(c, 1n+w), cj: N.lt(b, 1n+w),
    +eq: {flat(1n+w, a, c) == flat(1n+w, z, b) : Nat}) -> {a == z : Nat} & {c == b : Nat}:
  +k : Nat = 1n+w
  +p = flat(k, a, c)
  +q = flat(k, z, b)
  +rows = Equal.trans(Nat, a, Nat.div(p, k), z,
    Equal.sym(Nat, Nat.div(p, k), a, flat.row(a, c, w, ci)),
    Equal.trans(Nat, Nat.div(p, k), Nat.div(q, k), z, Equal.cong(Nat, Nat, x => Nat.div(x, k), p, q, eq), flat.row(z, b, w, cj)))
  (rows, N.add_left_cancel(Nat.mul(k, a), c, b, (%Equal.sym(Nat, a, z, rows) : {p == flat(k, _, b) : Nat}; eq)))

def split.words(+i: U32, +c: U32, +j: U32, +b: U32, both: {U32.to_nat(i) == U32.to_nat(j) : Nat} & {U32.to_nat(c) == U32.to_nat(b) : Nat}) ->
    {i == j : U32} & {c == b : U32}:
  (ra, cb) = both
  (L.u32_to_nat_inj(i, j, ra), L.u32_to_nat_inj(c, b, cb))

def offset.split.by(+i: U32, +c: U32, +j: U32, +b: U32, +u: U32, +v: U32, +w: Nat,
    ci: N.lt(U32.to_nat(c), 1n+w), cj: N.lt(U32.to_nat(b), 1n+w),
    ei: {U32.to_nat(u) == flat(1n+w, U32.to_nat(i), U32.to_nat(c)) : Nat},
    ej: {U32.to_nat(v) == flat(1n+w, U32.to_nat(j), U32.to_nat(b)) : Nat},
    e: {u == v : U32}) -> {i == j : U32} & {c == b : U32}:
  +p = flat(1n+w, U32.to_nat(i), U32.to_nat(c))
  +q = flat(1n+w, U32.to_nat(j), U32.to_nat(b))
  +eq = Equal.trans(Nat, p, U32.to_nat(u), q, Equal.sym(Nat, U32.to_nat(u), p, ei),
    Equal.trans(Nat, U32.to_nat(u), U32.to_nat(v), q, Equal.cong(U32, Nat, U32.to_nat, u, v, e), ej))
  split.words(i, c, j, b, flat.split(U32.to_nat(i), U32.to_nat(c), U32.to_nat(j), U32.to_nat(b), w, ci, cj, eq))

def offset.split(+i: U32, +c: U32, +j: U32, +b: U32, +d: Nat, +hd: N.lt(Nat.add(d, 7n), 32n),
    ri: N.lt(U32.to_nat(i), L.pow2(d)), rj: N.lt(U32.to_nat(j), L.pow2(d)), +ci: N.lt(U32.to_nat(c), 128n), +cj: N.lt(U32.to_nat(b), 128n),
    e: {offset(i, c) == offset(j, b) : U32}) -> {i == j : U32} & {c == b : U32}:
  offset.split.by(i, c, j, b, offset(i, c), offset(j, b), 127n, ci, cj,
    offset.exact.by(i, c, 128, nat.fit(i, c, d, hd, ri, ci)), offset.exact.by(j, b, 128, nat.fit(j, b, d, hd, rj, cj)), e)
