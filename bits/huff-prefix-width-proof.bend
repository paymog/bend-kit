import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F

def low(+v: U32, +width: U32) -> N.lt(U32.to_nat(U32.and(v, B.mask(width))), L.pow2(U32.to_nat(width))):
  +reduced : U32 = U32{F.low(32n, U32.to_nat(width), F.word(v))}
  %Equal.sym(U32, U32.and(v, B.mask(width)), reduced, F.and_mask_word(v, width)) : N.lt(U32.to_nat(_), L.pow2(U32.to_nat(width)))
  F.low_lt(32n, U32.to_nat(width), F.word(v))

def upper(test: Bool, +q: Nat, +r: Nat, +p: Nat, +b: Nat, +v: Nat, eq: {Nat.is_lt(q, b) == test : Bool},
    whole: {Nat.add(Nat.mul(q, p), r) == v : Nat}, bound: N.lt(v, Nat.mul(b, p))) -> N.lt(q, b):
  match test:
    case True{}: eq
    case False{}:
      +m = Nat.mul(b, p)
      +n = Nat.mul(q, p)
      +le = N.mul_le_mul_right(b, q, p, N.le_of_not_lt(q, b, eq))
      +fits = N.le_trans(m, n, v, le, (%whole : N.le(n, _); N.le_add_right(n, r)))
      Empty.absurd(N.lt(q, b), N.lt_irrefl(m)(N.lt_of_le_of_lt(m, v, m, fits, bound)))

def high(+v: U32, +gap: Nat, +width: Nat, bound: N.lt(U32.to_nat(v), L.pow2(Nat.add(width, gap)))) ->
    N.lt(U32.to_nat(U32.shrn(v, gap)), L.pow2(width)):
  match v:
    case U32{+w}:
      +d = U32.to_nat(U32{w})
      +q = F.high(32n, gap, w)
      +r = Word.to_nat(32n, F.low(32n, gap, w))
      +b = L.pow2(width)
      +p = L.pow2(gap)
      %Equal.sym(Nat, U32.to_nat(U32.shrn(U32{w}, gap)), q, F.shrn_high(gap, U32{w})) : N.lt(_, b)
      upper(Nat.is_lt(q, b), q, r, p, b, d, {==}, F.low_high(32n, gap, w),
        (%F.pow2_add(width, gap) : N.lt(d, _); bound))

def split_width(+root: U32, +len: U32, +wide: N.le(U32.to_nat(root), U32.to_nat(len))) ->
    {Nat.add(U32.to_nat(root), U32.to_nat(U32.sub(len, root))) == U32.to_nat(len) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(len, root)), Nat.sub(U32.to_nat(len), U32.to_nat(root)), L.u32_sub_nat(len, root, wide)) :
    {Nat.add(U32.to_nat(root), _) == U32.to_nat(len) : Nat}
  N.add_sub_of_le(U32.to_nat(root), U32.to_nat(len), wide)

def prefix(msb: Bool, +root: U32, +len: U32, +code: U32, wide: N.le(U32.to_nat(root), U32.to_nat(len)),
    valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len)))) -> N.lt(U32.to_nat(B.prefix(msb, root, len, code)), L.pow2(U32.to_nat(root))):
  match msb:
    case True{}:
      +r = U32.to_nat(root)
      +gap = U32.to_nat(U32.sub(len, root))
      high(code, gap, r, (%Equal.sym(Nat, Nat.add(r, gap), U32.to_nat(len), split_width(root, len, wide)) : N.lt(U32.to_nat(code), L.pow2(_)); valid))
    case False{}:
      low(B.rev(U32.to_nat(len), code, 0), root)
