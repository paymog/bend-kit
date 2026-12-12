import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./huff-assign-proof.bend as A
import ./huff-index-digits-proof.bend as D
import ./huff-reverse-geometry-proof.bend as Reverse
import ./huff-short-index-proof.bend as Short
import ./huff-stride-proof.bend as S
import ./huff-visited-prefix-proof.bend as V

def read(msb: Bool, +root: U32, +len: U32, +code: U32, +w: U32,
    +fits: N.le(U32.to_nat(len), U32.to_nat(root)), +wide: N.lt(U32.to_nat(root), 32n), +len_fit: N.lt(U32.to_nat(len), 32n),
    gap: N.lt(U32.to_nat(U32.sub(root, len)), 32n), valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len))),
    hit: S.Hit<A.repetitions(root, len), U32.to_nat(A.short_position(msb, root, len, code)), U32.to_nat(A.step_size(msb, len)), U32.to_nat(B.field(msb, root, w))>) ->
    {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}:
  match msb:
    case True{}:
      +q = B.field(True{}, root, w)
      +r = D.high(q, U32.sub(root, len))
      +h = B.field(True{}, len, w)
      Equal.trans(U32, h, r, code, Equal.sym(U32, r, h, D.high_prefix(w, len, root, fits, N.le_of_lt(U32.to_nat(root), 32n, wide))),
        V.msb(root, len, code, q, fits, wide, gap, valid, hit))
    case False{}:
      S.HitAt{rank, pos, eq} = hit
      +q = B.field(False{}, root, w)
      +h = B.field(False{}, len, w)
      +r = D.low(q, len)
      +wire = Short.wire(False{}, len, code)
      Equal.trans(U32, h, r, wire, Equal.sym(U32, r, h, D.low_prefix(w, len, root, fits)),
        V.low_eq(q, len, wire, rank, len_fit, Reverse.reversed_fits(U32.to_nat(len), code, N.le_of_lt(U32.to_nat(len), 32n, len_fit)), eq))
