import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-assign-proof.bend as A
import ./huff-index-digits-proof.bend as D
import ./huff-stride-proof.bend as Stride
import ./huff-prefix-width-proof.bend as Prefix
import ./huff-reverse-geometry-proof.bend as Rev
import ./huff-reverse-prefix-proof.bend as Reverse
import ./huff-kraft.bend as K

def normalized(msb: Bool, +width: U32, +v: U32) -> U32:
  Bool.pick(U32, msb, v, B.rev(U32.to_nat(width), v, 0))

def prefix(+msb: Bool, +root: U32, +len: U32, +v: U32) -> U32:
  D.high(normalized(msb, root, v), U32.sub(root, len))

def shl_fit(+l: Nat, +g: Nat, +r: Nat, +code: Nat, sizes: {Nat.add(l, g) == r : Nat}, fit: N.lt(r, 32n), small: N.lt(code, L.pow2(l))) ->
    N.lt(Nat.mul(code, L.pow2(g)), L.pow2(32n)):
  +end = Nat.mul(L.pow2(l), L.pow2(g))
  +start = Nat.mul(code, L.pow2(g))
  grow : N.lt(start, end) =
    (%K.scale_pow(g, code) : N.lt(_, end); %K.scale_pow(g, L.pow2(l)) : N.lt(K.scale(g, code), _); K.scale_lt(g, code, L.pow2(l), small))
  cap : N.lt(end, L.pow2(32n)) =
    (%F.pow2_add(l, g) : N.lt(_, L.pow2(32n)); %Equal.sym(Nat, Nat.add(l, g), r, sizes) : N.lt(L.pow2(_), L.pow2(32n)); F.pow2_lt(r, 32n, fit))
  N.lt_trans(start, end, L.pow2(32n), grow, cap)

def msb(+width: U32, +len: U32, +code: U32, +q: U32,
    fits: N.le(U32.to_nat(len), U32.to_nat(width)), +wide: N.lt(U32.to_nat(width), 32n),
    +gap_fit: N.lt(U32.to_nat(U32.sub(width, len)), 32n), valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len))),
    h: Stride.Hit<A.repetitions(width, len), U32.to_nat(A.short_position(True{}, width, len, code)), 1n, U32.to_nat(q)>) ->
    {prefix(True{}, width, len, q) == code : U32}:
  Stride.HitAt{+rank, inside, hit} = h
  +g = U32.to_nat(U32.sub(width, len))
  +l = U32.to_nat(len)
  +r = U32.to_nat(width)
  +p = L.pow2(g)
  +c = U32.to_nat(code)
  +v = U32.to_nat(q)
  +start = U32.to_nat(U32.shln(code, g))
  code_shift : {start == Nat.mul(c, p) : Nat} = F.shln_nat(code, g, shl_fit(l, g, r, c, Prefix.split_width(len, width, fits), wide, valid))
  exact : {Nat.add(Nat.mul(c, p), rank) == v : Nat} =
    (%code_shift : {Nat.add(_, rank) == v : Nat}; %N.mul_one(rank) : {Nat.add(start, _) == v : Nat}; hit)
  small : N.lt(rank, p) = (%F.shln_one_nat(g, gap_fit) : N.lt(rank, _); inside)
  quotient : {c == Nat.div(v, p) : Nat} = L.div_unique(p, c, rank, v, F.pow2_pos(g), small, exact)
  L.u32_to_nat_inj(D.high(q, U32.sub(width, len)), code, Equal.trans(Nat, U32.to_nat(D.high(q, U32.sub(width, len))), Nat.div(v, p), c,
    F.shrn_nat(q, g), Equal.sym(Nat, c, Nat.div(v, p), quotient)))

def low_eq(+q: U32, +len: U32, +code_rev: U32, +rank: Nat, +len_fit: N.lt(U32.to_nat(len), 32n),
    bound: N.lt(U32.to_nat(code_rev), L.pow2(U32.to_nat(len))),
    hit: {Nat.add(U32.to_nat(code_rev), Nat.mul(rank, U32.to_nat(U32.shln(1, U32.to_nat(len))))) == U32.to_nat(q) : Nat}) -> {D.low(q, len) == code_rev : U32}:
  +n = U32.to_nat(len)
  +r = U32.to_nat(code_rev)
  +p = L.pow2(n)
  +t = Nat.mul(rank, p)
  +v = U32.to_nat(q)
  exact : {Nat.add(t, r) == v : Nat} = (%N.add_comm(r, t) : {_ == v : Nat}; %F.shln_one_nat(n, len_fit) : {Nat.add(r, Nat.mul(rank, _)) == v : Nat}; hit)
  remainder : {r == Nat.mod(v, p) : Nat} = L.mod_unique(rank, r, v, p, bound, exact)
  L.u32_to_nat_inj(D.low(q, len), code_rev, Equal.trans(Nat, U32.to_nat(D.low(q, len)), Nat.mod(v, p), r,
    F.mask_mod(q, len, N.le_of_lt(n, 32n, len_fit)), Equal.sym(Nat, r, Nat.mod(v, p), remainder)))

def lsb(+width: U32, +len: U32, +code: U32, +q: U32,
    fits: N.le(U32.to_nat(len), U32.to_nat(width)), +wide: N.le(U32.to_nat(width), 32n),
    +len_fit: N.lt(U32.to_nat(len), 32n), valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len))),
    h: Stride.Hit<A.repetitions(width, len), U32.to_nat(A.short_position(False{}, width, len, code)), U32.to_nat(A.step_size(False{}, len)), U32.to_nat(q)>) ->
    {prefix(False{}, width, len, q) == code : U32}:
  Stride.HitAt{rank, inside, hit} = h
  +n = U32.to_nat(len)
  +g = U32.to_nat(U32.sub(width, len))
  +w = U32.to_nat(width)
  +rev = B.rev(n, code, 0)
  +total = Nat.add(n, g)
  +fit = N.le_of_lt(n, 32n, len_fit)
  +parts = Prefix.split_width(len, width, fits)
  start : {D.low(q, len) == rev : U32} = low_eq(q, len, rev, rank, len_fit, Rev.reversed_fits(n, code, fit), hit)
  slice : {prefix(False{}, width, len, q) == B.rev(n, q, 0) : U32} =
    (%parts : {U32.shrn(B.rev(_, q, 0), g) == B.rev(n, q, 0) : U32}; Reverse.high_rev(q, n, g, (%Equal.sym(Nat, total, w, parts) : N.le(_, 32n); wide)))
  %Equal.sym(U32, prefix(False{}, width, len, q), B.rev(n, q, 0), slice) : {_ == code : U32}
  %Reverse.low_rev(q, len, fit) : {_ == code : U32}
  %Equal.sym(U32, D.low(q, len), rev, start) : {B.rev(n, _, 0) == code : U32}
  Rev.involution(len, code, fit, valid)
