import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./huff-assignment-bounds-proof.bend as Bounds
import ./huff-count-nat-proof.bend as W
import ./huff-stride-proof.bend as S

def translate(+n: Nat, +b: Nat, +i: Nat, +s: Nat) -> {S.endpoint(n, Nat.add(b, i), s) == Nat.add(b, S.endpoint(n, i, s)) : Nat}:
  +k = Nat.mul(n, s)
  %Equal.sym(Nat, S.endpoint(n, Nat.add(b, i), s), Nat.add(Nat.add(b, i), k), S.end_sum(n, Nat.add(b, i), s)) : {_ == Nat.add(b, S.endpoint(n, i, s)) : Nat}
  %Equal.sym(Nat, S.endpoint(n, i, s), Nat.add(i, k), S.end_sum(n, i, s)) : {Nat.add(Nat.add(b, i), k) == Nat.add(b, _) : Nat}
  N.add_assoc(b, i, k)

def last_translate(n: Nat, +b: Nat, +i: Nat, +s: Nat) -> {S.last(n, Nat.add(b, i), s) == Nat.add(b, S.last(n, i, s)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: translate(p, b, i, s)

def min_last(n: Nat, +i: Nat, +s: Nat) -> N.le(i, S.last(n, i, s)):
  match n:
    case 0n: N.le_refl(i)
    case 1n+p: S.end_min(p, i, s)

def inside(+r: Nat, +p: Nat, +i: Nat, +s: Nat, h: N.lt(r, 1n+p)) -> N.le(Nat.add(i, Nat.mul(r, s)), S.last(1n+p, i, s)):
  %Equal.sym(Nat, S.endpoint(p, i, s), Nat.add(i, Nat.mul(p, s)), S.end_sum(p, i, s)) : N.le(Nat.add(i, Nat.mul(r, s)), _)
  N.add_le_add_left(Nat.mul(r, s), Nat.mul(p, s), i, N.mul_le_mul_right(r, p, s, N.le_of_lt_succ(r, p, h)))

def offset_rank(n: Nat, +i: Nat, +s: Nat, +q: Nat, +w: Nat, +r: Nat, edge: N.lt(S.last(n, i, s), w), below: N.lt(r, n), e: {Nat.add(i, Nat.mul(r, s)) == q : Nat}) -> N.lt(q, w):
  match n:
    case 0n: Empty.absurd(N.lt(q, w), N.lt_zero(r)(below))
    case 1n+ +p:
      %e : N.lt(_, w)
      N.lt_of_le_of_lt(Nat.add(i, Nat.mul(r, s)), S.last(1n+p, i, s), w, inside(r, p, i, s, below), edge)

def offset_fits(n: Nat, +i: Nat, +s: Nat, +q: Nat, +w: Nat, edge: N.lt(S.last(n, i, s), w), hit: S.Hit<n, i, s, q>) -> N.lt(q, w):
  S.HitAt{+r, below, e} = hit
  offset_rank(n, i, s, q, w, r, edge, below, e)

def next(+p: Nat, +i: Nat, +s: Nat) -> {S.endpoint(1n+p, i, s) == Nat.add(S.last(1n+p, i, s), s) : Nat}:
  +k = Nat.mul(p, s)
  %Equal.sym(Nat, S.endpoint(1n+p, i, s), Nat.add(i, Nat.add(s, k)), S.end_sum(1n+p, i, s)) : {_ == Nat.add(S.last(1n+p, i, s), s) : Nat}
  %Equal.sym(Nat, S.last(1n+p, i, s), Nat.add(i, k), S.end_sum(p, i, s)) : {Nat.add(i, Nat.add(s, k)) == Nat.add(_, s) : Nat}
  Equal.trans(Nat, Nat.add(i, Nat.add(s, k)), Nat.add(i, Nat.add(k, s)), Nat.add(Nat.add(i, k), s),
    Equal.cong(Nat, Nat, x => Nat.add(i, x), Nat.add(s, k), Nat.add(k, s), N.add_comm(s, k)),
    Equal.sym(Nat, Nat.add(Nat.add(i, k), s), Nat.add(i, Nat.add(k, s)), N.add_assoc(i, k, s)))

def room(n: Nat, +b: Nat, +i: Nat, +s: Nat, +w: Nat, +limit: Nat, edge: N.lt(S.last(n, i, s), w), step: N.le(s, w), ceiling: N.lt(Nat.add(Nat.add(b, w), w), limit)) ->
    N.lt(S.endpoint(n, Nat.add(b, i), s), limit):
  match n:
    case 0n:
      N.lt_trans(Nat.add(b, i), Nat.add(b, w), limit, N.add_lt_add_left(i, w, b, edge),
        N.lt_of_le_of_lt(Nat.add(b, w), Nat.add(Nat.add(b, w), w), limit, N.le_add_right(Nat.add(b, w), w), ceiling))
    case 1n+ +p:
      +end = S.last(1n+p, i, s)
      %Equal.sym(Nat, S.endpoint(1n+p, Nat.add(b, i), s), Nat.add(b, S.endpoint(1n+p, i, s)), translate(1n+p, b, i, s)) : N.lt(_, limit)
      %Equal.sym(Nat, S.endpoint(1n+p, i, s), Nat.add(end, s), next(p, i, s)) : N.lt(Nat.add(b, _), limit)
      %N.add_assoc(b, end, s) : N.lt(_, limit)
      N.lt_trans(Nat.add(Nat.add(b, end), s), Nat.add(Nat.add(b, w), w), limit,
        N.lt_of_lt_of_le(Nat.add(Nat.add(b, end), s), Nat.add(Nat.add(b, w), s), Nat.add(Nat.add(b, w), w),
          N.add_lt_add_right(Nat.add(b, end), Nat.add(b, w), s, N.add_lt_add_left(end, w, b, edge)),
          N.add_le_add_left(s, w, Nat.add(b, w), step)), ceiling)

def physical(+d: Nat, +n: Nat, +start: U32, +step: U32, +i: Nat, +limit: Nat, mod_eq: {L.pow2(32n) == limit : Nat},
    +st: {U32.to_nat(start) == i : Nat}, room: N.lt(S.endpoint(n, i, U32.to_nat(step)), limit), last: N.lt(S.last(n, i, U32.to_nat(step)), L.pow2(d))) ->
    Bounds.Bounds(d, n, start, step, limit):
  +s = U32.to_nat(step)
  +fit : N.lt(S.endpoint(n, U32.to_nat(start), s), limit) = (%Equal.sym(Nat, U32.to_nat(start), i, st) : N.lt(S.endpoint(n, _, s), limit); room)
  edge : N.lt(S.last(n, U32.to_nat(start), s), L.pow2(d)) = (%Equal.sym(Nat, U32.to_nat(start), i, st) : N.lt(S.last(n, _, s), L.pow2(d)); last)
  (S.fits(d, n, start, step, limit, mod_eq, fit, edge), fit)

def bounds(+n: Nat, +base: U32, +start: U32, +stride: U32, +d: Nat, +w: Nat, +limit: Nat, +mod_eq: {L.pow2(32n) == limit : Nat},
    +edge: N.lt(S.last(n, U32.to_nat(start), U32.to_nat(stride)), w), step: N.le(U32.to_nat(stride), w),
    cap: N.le(Nat.add(U32.to_nat(base), w), L.pow2(d)), +ceiling: N.lt(Nat.add(Nat.add(U32.to_nat(base), w), w), limit)) ->
    Bounds.Bounds(d, n, U32.add(base, start), stride, limit):
  +b = U32.to_nat(base)
  +i = U32.to_nat(start)
  +s = U32.to_nat(stride)
  +origin = Nat.add(b, i)
  +e = S.last(n, i, s)
  +inside = N.add_lt_add_left(e, w, b, edge)
  +start_in = N.add_le_add_left(i, e, b, min_last(n, i, s))
  +fit = N.lt_trans(origin, Nat.add(b, w), limit, N.lt_of_le_of_lt(origin, Nat.add(b, e), Nat.add(b, w), start_in, inside),
    N.lt_of_le_of_lt(Nat.add(b, w), Nat.add(Nat.add(b, w), w), limit, N.le_add_right(Nat.add(b, w), w), ceiling))
  physical(d, n, U32.add(base, start), stride, origin, limit, mod_eq, W.add(base, start, limit, mod_eq, fit),
    room(n, b, i, s, w, limit, edge, step, ceiling),
    (%Equal.sym(Nat, S.last(n, origin, s), Nat.add(b, e), last_translate(n, b, i, s)) : N.lt(_, L.pow2(d));
      N.lt_of_lt_of_le(Nat.add(b, e), Nat.add(b, w), L.pow2(d), inside, cap)))

type At<-n: Nat, -b: Nat, -i: Nat, -s: Nat, -q: Nat, -w: Nat> is Data:
  At{rank: Nat, valid: N.lt(rank, n), in_block: N.lt(Nat.add(i, Nat.mul(rank, s)), w),
    exact: {Nat.add(b, Nat.add(i, Nat.mul(rank, s))) == q : Nat}}

def unlift(+n: Nat, +b: Nat, +i: Nat, +s: Nat, +q: Nat, +w: Nat, edge: N.lt(S.last(n, i, s), w),
    hit: S.Hit<n, Nat.add(b, i), s, q>) -> At<n, b, i, s, q, w>:
  S.HitAt{+rank, +ok, e} = hit
  +k = Nat.mul(rank, s)
  At{rank, ok, offset_rank(n, i, s, Nat.add(i, k), w, rank, edge, ok, {==}),
    Equal.trans(Nat, Nat.add(b, Nat.add(i, k)), Nat.add(Nat.add(b, i), k), q,
      Equal.sym(Nat, Nat.add(Nat.add(b, i), k), Nat.add(b, Nat.add(i, k)), N.add_assoc(b, i, k)), e)}

def same_block(+n: Nat, +b: Nat, +i: Nat, +s: Nat, +q: Nat, +w: Nat, +offset: Nat,
    hit: At<n, b, i, s, q, w>, here: {Nat.add(b, offset) == q : Nat}) -> S.Hit<n, i, s, offset>:
  At{+rank, ok, small, e} = hit
  +r = Nat.add(i, Nat.mul(rank, s))
  S.HitAt{rank, ok, N.add_left_cancel(b, r, offset,
    Equal.trans(Nat, Nat.add(b, r), q, Nat.add(b, offset), e, Equal.sym(Nat, Nat.add(b, offset), q, here)))}
