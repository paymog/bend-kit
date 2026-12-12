import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./huff-assign-proof.bend as A
import ./huff-long-index-proof.bend as Long
import ./huff-physical-stride-proof.bend as P
import ./huff-protected-root-fold-proof.bend as Gap
import ./huff-secondary-slot-proof.bend as Slot
import ./huff-secondary-visit-proof.bend as V
import ./huff-short-index-proof.bend as Short

def same_block(+msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +w: U32, +e: U32, +q: U32,
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)), +wide: N.lt(U32.to_nat(max), 32n),
    nth: {B.field(msb, root, w) == B.prefix(msb, root, len, code) : U32},
    address: {Nat.add(U32.to_nat(Slot.base(e)), U32.to_nat(Long.local_offset(msb, w, root, max))) == U32.to_nat(q) : Nat},
    hit: P.At<A.repetitions(max, len), U32.to_nat(Slot.base(e)), U32.to_nat(Long.local_start(msb, root, len, max, code)),
      U32.to_nat(A.step_size(msb, U32.sub(len, root))), U32.to_nat(q), L.pow2(U32.to_nat(U32.sub(max, root)))>) ->
    {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}:
  +r = U32.to_nat(root)
  +l = U32.to_nat(len)
  +m = U32.to_nat(max)
  +len_fit = N.lt_of_le_of_lt(l, m, 32n, b, wide)
  +rm = N.le_trans(r, l, m, a, b)
  V.read(msb, w, root, len, max, code, a, b, wide, Gap.gap_fit(max, len, b, wide), Gap.gap_fit(len, root, a, len_fit), Gap.gap_fit(max, root, rm, wide), nth,
    P.same_block(A.repetitions(max, len), U32.to_nat(Slot.base(e)), U32.to_nat(Long.local_start(msb, root, len, max, code)), U32.to_nat(A.step_size(msb, U32.sub(len, root))),
      U32.to_nat(q), L.pow2(U32.to_nat(U32.sub(max, root))), U32.to_nat(Long.local_offset(msb, w, root, max)), hit, address))
