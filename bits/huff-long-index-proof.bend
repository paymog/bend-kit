import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-assign-proof.bend as A
import ./huff-count-nat-proof.bend as W
import ./huff-index-digits-proof.bend as D
import ./huff-prefix-width-proof.bend as Prefix
import ./huff-short-index-proof.bend as Short
import ./huff-stride-proof.bend as Stride

def reversed_sum(+a: U32, +b: U32, le: N.le(U32.to_nat(a), U32.to_nat(b))) -> {Nat.add(U32.to_nat(U32.sub(b, a)), U32.to_nat(a)) == U32.to_nat(b) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(U32.sub(b, a))
  Equal.trans(Nat, Nat.add(y, x), Nat.add(x, y), U32.to_nat(b), N.add_comm(y, x), Prefix.split_width(a, b, le))

def widths(+root: U32, +len: U32, +max: U32, +r: N.le(U32.to_nat(root), U32.to_nat(len)), +m: N.le(U32.to_nat(len), U32.to_nat(max))) ->
    {Nat.add(U32.to_nat(U32.sub(max, len)), U32.to_nat(U32.sub(len, root))) == U32.to_nat(U32.sub(max, root)) : Nat}:
  +gap = U32.to_nat(U32.sub(max, len))
  +tail = U32.to_nat(U32.sub(len, root))
  +sub = U32.to_nat(U32.sub(max, root))
  +n = U32.to_nat(root)
  +bound = U32.to_nat(max)
  +len_n = U32.to_nat(len)
  left : {Nat.add(Nat.add(gap, tail), n) == bound : Nat} = D.add_fit(gap, tail, n, len_n, bound, reversed_sum(root, len, r), reversed_sum(len, max, m))
  right : {Nat.add(sub, n) == bound : Nat} = reversed_sum(root, max, N.le_trans(n, len_n, bound, r, m))
  N.add_right_cancel(Nat.add(gap, tail), n, sub, Equal.trans(Nat, Nat.add(Nat.add(gap, tail), n), bound, Nat.add(sub, n), left, Equal.sym(Nat, Nat.add(sub, n), bound, right)))

def tail_fits(+root: U32, +len: U32, +max: U32, +r: N.le(U32.to_nat(root), U32.to_nat(len)), +m: N.le(U32.to_nat(len), U32.to_nat(max))) ->
    N.le(U32.to_nat(U32.sub(len, root)), U32.to_nat(U32.sub(max, root))):
  +tail = U32.to_nat(U32.sub(len, root))
  +gap = U32.to_nat(U32.sub(max, len))
  %widths(root, len, max, r, m) : N.le(tail, _)
  N.le_add_left(tail, gap)

def lsb_widths(+root: U32, +len: U32, +max: U32, +r: N.le(U32.to_nat(root), U32.to_nat(len)), +m: N.le(U32.to_nat(len), U32.to_nat(max))) ->
    {U32.to_nat(U32.sub(U32.sub(max, root), U32.sub(len, root))) == U32.to_nat(U32.sub(max, len)) : Nat}:
  +tail = U32.to_nat(U32.sub(len, root))
  +sub = U32.to_nat(U32.sub(max, root))
  +gap = U32.to_nat(U32.sub(max, len))
  +e = widths(root, len, max, r, m)
  %Equal.sym(Nat, U32.to_nat(U32.sub(U32.sub(max, root), U32.sub(len, root))), Nat.sub(sub, tail),
    L.u32_sub_nat(U32.sub(max, root), U32.sub(len, root), tail_fits(root, len, max, r, m))) : {_ == gap : Nat}
  %e : {Nat.sub(_, tail) == gap : Nat}
  N.add_sub_cancel(gap, tail)

def root_slot(msb: Bool, +w: U32, +root: U32, +len: U32, +code: U32, fits: N.le(U32.to_nat(root), U32.to_nat(len)),
    wide: N.le(U32.to_nat(len), 32n), read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}) ->
    {B.field(msb, root, w) == B.prefix(msb, root, len, code) : U32}:
  match msb:
    case True{}:
      +gap = U32.sub(len, root)
      Equal.trans(U32, B.field(True{}, root, w), D.high(B.field(True{}, len, w), gap), D.high(code, gap),
        Equal.sym(U32, D.high(B.field(True{}, len, w), gap), B.field(True{}, root, w), D.high_prefix(w, root, len, fits, wide)),
        Equal.cong(U32, U32, n => D.high(n, gap), B.field(True{}, len, w), code, read))
    case False{}:
      +c = Short.wire(False{}, len, code)
      Equal.trans(U32, B.field(False{}, root, w), D.low(B.field(False{}, len, w), root), D.low(c, root),
        Equal.sym(U32, D.low(B.field(False{}, len, w), root), B.field(False{}, root, w), D.low_prefix(w, root, len, fits)),
        Equal.cong(U32, U32, n => D.low(n, root), B.field(False{}, len, w), c, read))

def local_offset(+msb: Bool, +w: U32, +root: U32, +max: U32) -> U32:
  +all = B.field(msb, max, w)
  Bool.pick(U32, msb, D.low(all, U32.sub(max, root)), D.high(all, root))

def local_start(msb: Bool, +root: U32, +len: U32, +max: U32, +code: U32) -> U32:
  +tail = U32.sub(len, root)
  +gap = U32.sub(max, len)
  Bool.pick(U32, msb, U32.shln(D.low(code, tail), U32.to_nat(gap)), D.high(Short.wire(False{}, len, code), root))

def msb_hit(+w: U32, +root: U32, +len: U32, +max: U32, +code: U32, fits: N.le(U32.to_nat(root), U32.to_nat(len)),
    +wide: N.le(U32.to_nat(len), U32.to_nat(max)), max_fit: N.le(U32.to_nat(max), 32n), gap_fit: N.lt(U32.to_nat(U32.sub(max, len)), 32n),
    read: {B.field(True{}, len, w) == code : U32}) ->
    Stride.Hit<A.repetitions(max, len), U32.to_nat(local_start(True{}, root, len, max, code)), 1n, U32.to_nat(local_offset(True{}, w, root, max))>:
  +all = B.field(True{}, max, w)
  +g = U32.sub(max, len)
  +t = U32.sub(len, root)
  +s = U32.sub(max, root)
  +offset = local_offset(True{}, w, root, max)
  +part = D.low(code, t)
  +head = B.field(True{}, len, w)
  first : {D.high(offset, g) == D.low(D.high(all, g), t) : U32} =
    Equal.sym(U32, D.low(D.high(all, g), t), D.high(offset, g), D.slice(all, g, t, s, widths(root, len, max, fits, wide)))
  second : {D.low(D.high(all, g), t) == part : U32} =
    Equal.cong(U32, U32, n => D.low(n, t), D.high(all, g), code, Equal.trans(U32, D.high(all, g), head, code, D.high_prefix(w, len, max, wide, max_fit), read))
  Short.msb_digit(offset, g, part, gap_fit, Equal.trans(U32, D.high(offset, g), D.low(D.high(all, g), t), part, first, second))

def lsb_hit(+w: U32, +root: U32, +len: U32, +max: U32, +code: U32, +fits: N.le(U32.to_nat(root), U32.to_nat(len)),
    +wide: N.le(U32.to_nat(len), U32.to_nat(max)), max_fit: N.le(U32.to_nat(max), 32n), t_fit: N.lt(U32.to_nat(U32.sub(len, root)), 32n),
    gap_fit: N.lt(U32.to_nat(U32.sub(max, len)), 32n), read: {B.field(False{}, len, w) == Short.wire(False{}, len, code) : U32}) ->
    Stride.Hit<A.repetitions(max, len), U32.to_nat(local_start(False{}, root, len, max, code)), U32.to_nat(A.step_size(False{}, U32.sub(len, root))),
      U32.to_nat(local_offset(False{}, w, root, max))>:
  +all = B.field(False{}, max, w)
  +g = U32.sub(max, len)
  +t = U32.sub(len, root)
  +s = U32.sub(max, root)
  +offset = local_offset(False{}, w, root, max)
  +part = local_start(False{}, root, len, max, code)
  +rev = Short.wire(False{}, len, code)
  +head = B.field(False{}, len, w)
  first : {D.low(offset, t) == D.high(D.low(all, len), root) : U32} = D.slice(all, root, t, len, Prefix.split_width(root, len, fits))
  second : {D.high(D.low(all, len), root) == part : U32} = Equal.cong(U32, U32, n => D.high(n, root), D.low(all, len), rev,
    Equal.trans(U32, D.low(all, len), head, rev, D.low_prefix(w, len, max, wide), read))
  offset_fits : N.lt(U32.to_nat(offset), L.pow2(U32.to_nat(s))) = D.high_fits(all, root, max, N.le_trans(U32.to_nat(root), U32.to_nat(len), U32.to_nat(max), fits, wide), F.mask_lt(w, max))
  rank_fits : N.lt(U32.to_nat(D.high(offset, t)), L.pow2(U32.to_nat(g))) =
    (%lsb_widths(root, len, max, fits, wide) : N.lt(U32.to_nat(D.high(offset, t)), L.pow2(_)); D.high_fits(offset, t, s, tail_fits(root, len, max, fits, wide), offset_fits))
  Short.lsb_digit(offset, g, t, part, t_fit, gap_fit, Equal.trans(U32, D.low(offset, t), D.high(D.low(all, len), root), part, first, second), rank_fits)

def lift(+n: Nat, +base: U32, +start: U32, +step: U32, +index: U32, +limit: Nat, +mod_eq: {L.pow2(32n) == limit : Nat},
    +room: N.lt(Nat.add(U32.to_nat(base), U32.to_nat(index)), limit),
    h: Stride.Hit<n, U32.to_nat(start), U32.to_nat(step), U32.to_nat(index)>) ->
    Stride.Hit<n, U32.to_nat(U32.add(base, start)), U32.to_nat(step), U32.to_nat(U32.add(base, index))>:
  Stride.HitAt{+rank, inside, +equation} = h
  +a = U32.to_nat(base)
  +b = U32.to_nat(start)
  +c = U32.to_nat(index)
  +k = Nat.mul(rank, U32.to_nat(step))
  +s = Nat.add(a, b)
  +i = Nat.add(a, c)
  le : N.le(b, c) = (%equation : N.le(b, _); N.le_add_right(b, k))
  +st_room = N.lt_of_le_of_lt(s, i, limit, N.add_le_add_left(b, c, a, le), room)
  +st = W.add(base, start, limit, mod_eq, st_room)
  +it = W.add(base, index, limit, mod_eq, room)
  +left = U32.to_nat(U32.add(base, start))
  +right = U32.to_nat(U32.add(base, index))
  exact : {Nat.add(left, k) == right : Nat} =
    (%Equal.sym(Nat, left, s, st) : {Nat.add(_, k) == right : Nat}
     %Equal.sym(Nat, right, i, it) : {Nat.add(s, k) == _ : Nat}
     %Equal.sym(Nat, Nat.add(s, k), Nat.add(a, Nat.add(b, k)), N.add_assoc(a, b, k)) : {_ == i : Nat}
     Equal.cong(Nat, Nat, v => Nat.add(a, v), Nat.add(b, k), c, equation))
  Stride.HitAt{rank, inside, exact}

def physical(+msb: Bool, +w: U32, +root: U32, +len: U32, +max: U32, +code: U32, +entry: U32, +limit: Nat,
    modulus: {L.pow2(32n) == limit : Nat}, room: N.lt(Nat.add(U32.to_nat(U32.shrn(entry, 5n)), U32.to_nat(local_offset(msb, w, root, max))), limit),
    h: Stride.Hit<A.repetitions(max, len), U32.to_nat(local_start(msb, root, len, max, code)), U32.to_nat(A.step_size(msb, U32.sub(len, root))),
      U32.to_nat(local_offset(msb, w, root, max))>) ->
    Stride.Hit<A.repetitions(max, len), U32.to_nat(A.sub_position(msb, root, max, len, code, entry)), U32.to_nat(A.step_size(msb, U32.sub(len, root))),
      U32.to_nat(U32.add(U32.shrn(entry, 5n), local_offset(msb, w, root, max)))>:
  lift(A.repetitions(max, len), U32.shrn(entry, 5n), local_start(msb, root, len, max, code), A.step_size(msb, U32.sub(len, root)),
    local_offset(msb, w, root, max), limit, modulus, room, h)
