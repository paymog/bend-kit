import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-assign-proof.bend as A
import ./huff-index-digits-proof.bend as D
import ./huff-stride-proof.bend as Stride
import ./huff-prefix-width-proof.bend as Prefix

def wire(msb: Bool, +len: U32, +code: U32) -> U32:
  Bool.pick(U32, msb, code, B.rev(U32.to_nat(len), code, 0))

def as_nat(+v: U32) -> N.lt(U32.to_nat(v), L.pow2(32n)):
  %F.word_nat(v) : N.lt(_, L.pow2(32n))
  L.word_to_nat_lt(32n, F.word(v))

def field_fits(msb: Bool, +w: U32, +len: U32, fit: N.le(U32.to_nat(len), 32n)) -> N.lt(U32.to_nat(B.field(msb, len, w)), L.pow2(U32.to_nat(len))):
  match msb:
    case False{}: F.mask_lt(w, len)
    case True{}:
      +a = U32.to_nat(len)
      +b = U32.to_nat(U32.sub(32, len))
      Prefix.high(w, b, a, (%Equal.sym(Nat, Nat.add(a, b), 32n, F.complement_sum(len, fit)) : N.lt(U32.to_nat(w), L.pow2(_)); as_nat(w)))

def start_nat(+code: U32, +k: Nat, +r: Nat, +x: Nat, split: {Nat.add(Nat.mul(U32.to_nat(code), L.pow2(k)), r) == x : Nat},
    room: N.lt(x, L.pow2(32n))) -> {U32.to_nat(U32.shln(code, k)) == Nat.mul(U32.to_nat(code), L.pow2(k)) : Nat}:
  +start = Nat.mul(U32.to_nat(code), L.pow2(k))
  +all = Nat.add(start, r)
  F.shln_nat(code, k, N.lt_of_le_of_lt(start, x, L.pow2(32n), (%split : N.le(start, _); N.le_add_right(start, r)), room))

def msb_digit(+all: U32, +gap: U32, +code: U32, gap_fit: N.lt(U32.to_nat(gap), 32n), eq: {D.high(all, gap) == code : U32}) ->
    Stride.Hit<U32.to_nat(U32.shln(1, U32.to_nat(gap))), U32.to_nat(U32.shln(code, U32.to_nat(gap))), 1n, U32.to_nat(all)>:
  +k = U32.to_nat(gap)
  +rank = U32.to_nat(D.low(all, gap))
  +start = Nat.mul(U32.to_nat(code), L.pow2(k))
  +walk : {Nat.add(start, rank) == U32.to_nat(all) : Nat} = (%eq : {Nat.add(Nat.mul(U32.to_nat(_), L.pow2(k)), rank) == U32.to_nat(all) : Nat}; D.divide(all, gap))
  begin : {U32.to_nat(U32.shln(code, k)) == start : Nat} = start_nat(code, k, rank, U32.to_nat(all), walk, as_nat(all))
  visit : {Nat.add(U32.to_nat(U32.shln(code, k)), Nat.mul(rank, 1n)) == U32.to_nat(all) : Nat} =
    (%Equal.sym(Nat, U32.to_nat(U32.shln(code, k)), start, begin) : {Nat.add(_, Nat.mul(rank, 1n)) == U32.to_nat(all) : Nat}
     %Equal.sym(Nat, Nat.mul(rank, 1n), rank, N.mul_one(rank)) : {Nat.add(start, _) == U32.to_nat(all) : Nat}; walk)
  Stride.HitAt{rank, (%Equal.sym(Nat, U32.to_nat(U32.shln(1, k)), L.pow2(k), F.shln_one_nat(k, gap_fit)) : N.lt(rank, _); F.mask_lt(all, gap)), visit}

def lsb_digit(+all: U32, +gap: U32, +len: U32, +code_rev: U32, len_fit: N.lt(U32.to_nat(len), 32n), gap_fit: N.lt(U32.to_nat(gap), 32n),
    eq: {D.low(all, len) == code_rev : U32}, rank_fit: N.lt(U32.to_nat(D.high(all, len)), L.pow2(U32.to_nat(gap)))) ->
    Stride.Hit<U32.to_nat(U32.shln(1, U32.to_nat(gap))), U32.to_nat(code_rev), U32.to_nat(A.step_size(False{}, len)), U32.to_nat(all)>:
  +k = U32.to_nat(len)
  +rank = U32.to_nat(D.high(all, len))
  +step = L.pow2(k)
  +n = U32.to_nat(gap)
  +start = U32.to_nat(code_rev)
  walk : {Nat.add(Nat.mul(rank, step), start) == U32.to_nat(all) : Nat} =
    (%eq : {Nat.add(Nat.mul(rank, step), U32.to_nat(_)) == U32.to_nat(all) : Nat}; D.divide(all, len))
  visit : {Nat.add(start, Nat.mul(rank, U32.to_nat(U32.shln(1, k)))) == U32.to_nat(all) : Nat} =
    (%Equal.sym(Nat, U32.to_nat(U32.shln(1, k)), step, F.shln_one_nat(k, len_fit)) : {Nat.add(start, Nat.mul(rank, _)) == U32.to_nat(all) : Nat}
     %N.add_comm(Nat.mul(rank, step), start) : {_ == U32.to_nat(all) : Nat}; walk)
  Stride.HitAt{rank, (%Equal.sym(Nat, U32.to_nat(U32.shln(1, n)), L.pow2(n), F.shln_one_nat(n, gap_fit)) : N.lt(rank, _); rank_fit), visit}

def msb_hit(+w: U32, +root: U32, +len: U32, +code: U32, wide: N.le(U32.to_nat(root), 32n), fits: N.le(U32.to_nat(len), U32.to_nat(root)),
    gap_fit: N.lt(U32.to_nat(U32.sub(root, len)), 32n), read: {B.field(True{}, len, w) == code : U32}) ->
    Stride.Hit<A.repetitions(root, len), U32.to_nat(A.short_position(True{}, root, len, code)), 1n, U32.to_nat(B.field(True{}, root, w))>:
  +all = B.field(True{}, root, w)
  +gap = U32.sub(root, len)
  msb_digit(all, gap, code, gap_fit, Equal.trans(U32, D.high(all, gap), B.field(True{}, len, w), code, D.high_prefix(w, len, root, fits, wide), read))

def lsb_hit(+w: U32, +root: U32, +len: U32, +code: U32, +fits: N.le(U32.to_nat(len), U32.to_nat(root)),
    len_fit: N.lt(U32.to_nat(len), 32n), gap_fit: N.lt(U32.to_nat(U32.sub(root, len)), 32n), read: {B.field(False{}, len, w) == wire(False{}, len, code) : U32}) ->
    Stride.Hit<A.repetitions(root, len), U32.to_nat(A.short_position(False{}, root, len, code)), U32.to_nat(A.step_size(False{}, len)), U32.to_nat(B.field(False{}, root, w))>:
  +all = B.field(False{}, root, w)
  +rev = wire(False{}, len, code)
  eq : {D.low(all, len) == rev : U32} = Equal.trans(U32, D.low(all, len), B.field(False{}, len, w), rev, D.low_prefix(w, len, root, fits), read)
  lsb_digit(all, U32.sub(root, len), len, rev, len_fit, gap_fit, eq, D.high_fits(all, len, root, fits, F.mask_lt(w, root)))
