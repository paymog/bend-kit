import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-fill-proof.bend as Fill
import ./huff-assign-proof.bend as A
import ./huff-block-proof.bend as Blocks
import ./huff-prefix-width-proof.bend as Prefix
import ./huff-reverse-geometry-proof.bend as Reverse
import ./huff-stride-proof.bend as Stride
import ./huff-visited-prefix-proof.bend as V

def Bounds(+d: Nat, +n: Nat, +i: U32, +s: U32, +limit: Nat) -> Type:
  Fill.fits(d, n, i, s) & N.lt(Stride.endpoint(n, U32.to_nat(i), U32.to_nat(s)), limit)

def upper_msb(+q: Nat, +l: Nat, +g: Nat, +d: Nat, width: {Nat.add(l, g) == d : Nat}, code: N.lt(q, L.pow2(l))) ->
    N.le(Nat.add(Nat.mul(q, L.pow2(g)), L.pow2(g)), L.pow2(d)):
  +p = L.pow2(g)
  +b = L.pow2(l)
  +k = Nat.mul(q, p)
  +e = N.add_comm(k, p)
  +right = Equal.trans(Nat, L.pow2(d), L.pow2(Nat.add(l, g)), Nat.mul(b, p),
    Equal.sym(Nat, L.pow2(Nat.add(l, g)), L.pow2(d), Equal.cong(Nat, Nat, L.pow2, Nat.add(l, g), d, width)), F.pow2_add(l, g))
  %Equal.sym(Nat, Nat.add(k, p), Nat.mul(1n+q, p), e) : N.le(_, L.pow2(d))
  %Equal.sym(Nat, L.pow2(d), Nat.mul(b, p), right) : N.le(Nat.mul(1n+q, p), _)
  N.mul_le_mul_right(1n+q, b, p, N.succ_le_of_lt(q, b, code))

def upper_lsb(+l: Nat, +g: Nat, +d: Nat, width: {Nat.add(l, g) == d : Nat}) -> {Nat.mul(L.pow2(g), L.pow2(l)) == L.pow2(d) : Nat}:
  +a = L.pow2(g)
  +b = L.pow2(l)
  Equal.trans(Nat, Nat.mul(a, b), Nat.mul(b, a), L.pow2(d), N.mul_comm(a, b),
    Equal.trans(Nat, Nat.mul(b, a), L.pow2(Nat.add(l, g)), L.pow2(d), Equal.sym(Nat, L.pow2(Nat.add(l, g)), Nat.mul(b, a), F.pow2_add(l, g)),
      Equal.cong(Nat, Nat, L.pow2, Nat.add(l, g), d, width)))

def last_msb(+p: Nat, +start: Nat, +cap: Nat, h: N.le(Nat.add(start, 1n+p), cap)) -> N.lt(Stride.last(1n+p, start, 1n), cap):
  %Equal.sym(Nat, Stride.endpoint(p, start, 1n), Nat.add(start, Nat.mul(p, 1n)), Stride.end_sum(p, start, 1n)) : N.lt(_, cap)
  %Equal.sym(Nat, Nat.mul(p, 1n), p, N.mul_one(p)) : N.lt(Nat.add(start, _), cap)
  N.lt_of_lt_of_le(Nat.add(start, p), Nat.add(start, 1n+p), cap,
    N.add_lt_add_left(p, 1n+p, start, N.lt_succ_self(p)), h)

def last_lsb(+p: Nat, +start: Nat, +step: Nat, +cap: Nat, edge: {Nat.mul(1n+p, step) == cap : Nat}, small: N.lt(start, step)) ->
    N.lt(Stride.last(1n+p, start, step), cap):
  +t = Nat.mul(p, step)
  %Equal.sym(Nat, Stride.endpoint(p, start, step), Nat.add(start, t), Stride.end_sum(p, start, step)) : N.lt(_, cap)
  %Equal.sym(Nat, Nat.add(start, t), Nat.add(t, start), N.add_comm(start, t)) : N.lt(_, cap)
  %edge : N.lt(Nat.add(t, start), _)
  Blocks.end_before(p, step, start, small)

def guarded(+d: Nat, +rest: Nat, +i: U32, +s: U32, +limit: Nat, eq: {L.pow2(32n) == limit : Nat},
    +edge: N.lt(Stride.last(1n+rest, U32.to_nat(i), U32.to_nat(s)), L.pow2(d)), step: N.le(U32.to_nat(s), L.pow2(d)),
    total: N.lt(Nat.double(L.pow2(d)), limit)) -> Bounds(d, 1n+rest, i, s, limit):
  +a = U32.to_nat(i)
  +b = U32.to_nat(s)
  +end = L.pow2(d)
  +last = Stride.endpoint(rest, a, b)
  +next = Stride.endpoint(1n+rest, a, b)
  +prod = Nat.mul(rest, b)
  split : {next == Nat.add(last, b) : Nat} =
    (%Equal.sym(Nat, next, Nat.add(a, Nat.mul(1n+rest, b)), Stride.end_sum(1n+rest, a, b)) : {_ == Nat.add(last, b) : Nat}
     %Equal.sym(Nat, last, Nat.add(a, prod), Stride.end_sum(rest, a, b)) : {Nat.add(a, Nat.add(b, prod)) == Nat.add(_, b) : Nat}
     %Equal.sym(Nat, Nat.add(b, prod), Nat.add(prod, b), N.add_comm(b, prod)) : {Nat.add(a, _) == Nat.add(Nat.add(a, prod), b) : Nat}
     Equal.sym(Nat, Nat.add(Nat.add(a, prod), b), Nat.add(a, Nat.add(prod, b)), N.add_assoc(a, prod, b)))
  room : N.lt(Nat.add(last, b), Nat.double(end)) =
    (%Equal.sym(Nat, Nat.double(end), Nat.add(end, end), N.double_eq_add(end)) : N.lt(Nat.add(last, b), _);
    N.lt_of_lt_of_le(Nat.add(last, b), Nat.add(end, b), Nat.add(end, end), N.add_lt_add_right(last, end, b, edge), N.add_le_add_left(b, end, end, step)))
  +final : N.lt(next, limit) = N.lt_trans(next, Nat.double(end), limit,
    (%Equal.sym(Nat, next, Nat.add(last, b), split) : N.lt(_, Nat.double(end)); room), total)
  (Stride.fits(d, 1n+rest, i, s, limit, eq, final, edge), final)

def msb_plan(n: Nat, +d: Nat, +i: U32, +limit: Nat, mod_eq: {L.pow2(32n) == limit : Nat},
    positive: N.lt(0n, n), whole: N.le(Nat.add(U32.to_nat(i), n), L.pow2(d)), total: N.lt(Nat.double(L.pow2(d)), limit)) ->
    Bounds(d, n, i, 1, limit):
  match n:
    case 0n: Empty.absurd(Bounds(d, 0n, i, 1, limit), N.lt_zero(0n)(positive))
    case 1n+ +p:
      guarded(d, p, i, 1, limit, mod_eq, last_msb(p, U32.to_nat(i), L.pow2(d), whole), N.succ_le_of_lt(0n, L.pow2(d), F.pow2_pos(d)), total)

def lsb_plan(n: Nat, +d: Nat, +i: U32, +s: U32, +limit: Nat, mod_eq: {L.pow2(32n) == limit : Nat},
    positive: N.lt(0n, n), whole: {Nat.mul(n, U32.to_nat(s)) == L.pow2(d) : Nat}, start: N.lt(U32.to_nat(i), U32.to_nat(s)),
    total: N.lt(Nat.double(L.pow2(d)), limit)) -> Bounds(d, n, i, s, limit):
  match n:
    case 0n: Empty.absurd(Bounds(d, 0n, i, s, limit), N.lt_zero(0n)(positive))
    case 1n+ +p:
      +b = U32.to_nat(s)
      +end = L.pow2(d)
      +eq : {Nat.mul(1n+p, b) == end : Nat} = whole
      step : N.le(b, end) = (%eq : N.le(b, _); N.le_add_right(b, Nat.mul(p, b)))
      guarded(d, p, i, s, limit, mod_eq, last_lsb(p, U32.to_nat(i), b, end, eq, start), step, total)

def short(msb: Bool, +root: U32, +len: U32, +code: U32, +limit: Nat, mod_eq: {L.pow2(32n) == limit : Nat},
    fits: N.le(U32.to_nat(len), U32.to_nat(root)), root_fit: N.lt(U32.to_nat(root), 32n), +len_fit: N.lt(U32.to_nat(len), 32n),
    gap_fit: N.lt(U32.to_nat(U32.sub(root, len)), 32n), +valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len))),
    total: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit)) ->
    Bounds(U32.to_nat(root), A.repetitions(root, len), A.short_position(msb, root, len, code), A.step_size(msb, len), limit):
  match msb:
    case True{}:
      +d = U32.to_nat(root)
      +l = U32.to_nat(len)
      +g = U32.to_nat(U32.sub(root, len))
      +n = A.repetitions(root, len)
      +width = Prefix.split_width(len, root, fits)
      +count = F.shln_one_nat(g, gap_fit)
      positive : N.lt(0n, n) = (%Equal.sym(Nat, n, L.pow2(g), count) : N.lt(0n, _); F.pow2_pos(g))
      +i = A.short_position(True{}, root, len, code)
      +c = U32.to_nat(code)
      shift : {U32.to_nat(i) == Nat.mul(c, L.pow2(g)) : Nat} = F.shln_nat(code, g, V.shl_fit(l, g, d, c, width, root_fit, valid))
      edge : N.le(Nat.add(U32.to_nat(i), n), L.pow2(d)) =
        (%Equal.sym(Nat, U32.to_nat(i), Nat.mul(c, L.pow2(g)), shift) : N.le(Nat.add(_, n), L.pow2(d))
         %Equal.sym(Nat, n, L.pow2(g), count) : N.le(Nat.add(Nat.mul(c, L.pow2(g)), _), L.pow2(d))
         upper_msb(c, l, g, d, width, valid))
      msb_plan(n, d, i, limit, mod_eq, positive, edge, total)
    case False{}:
      +d = U32.to_nat(root)
      +l = U32.to_nat(len)
      +g = U32.to_nat(U32.sub(root, len))
      +n = A.repetitions(root, len)
      +width = Prefix.split_width(len, root, fits)
      +count = F.shln_one_nat(g, gap_fit)
      positive : N.lt(0n, n) = (%Equal.sym(Nat, n, L.pow2(g), count) : N.lt(0n, _); F.pow2_pos(g))
      +i = A.short_position(False{}, root, len, code)
      +s = A.step_size(False{}, len)
      +step = F.shln_one_nat(l, len_fit)
      edge : {Nat.mul(n, U32.to_nat(s)) == L.pow2(d) : Nat} =
        (%Equal.sym(Nat, n, L.pow2(g), count) : {Nat.mul(_, U32.to_nat(s)) == L.pow2(d) : Nat}
         %Equal.sym(Nat, U32.to_nat(s), L.pow2(l), step) : {Nat.mul(L.pow2(g), _) == L.pow2(d) : Nat}
         upper_lsb(l, g, d, width))
      small : N.lt(U32.to_nat(i), U32.to_nat(s)) = (%Equal.sym(Nat, U32.to_nat(s), L.pow2(l), step) : N.lt(U32.to_nat(i), _);
        Reverse.reversed_fits(l, code, N.le_of_lt(l, 32n, len_fit)))
      lsb_plan(n, d, i, s, limit, mod_eq, positive, edge, small, total)
