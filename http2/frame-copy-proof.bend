# A payload copy at offset 9 leaves header bytes 0-8 unchanged.
import Base
import ../bytes/append-proof.bend as Packed
import ../bytes/append-reads-proof.bend as AppendReads
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def kept(+m: U32, +depth: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +j: U32, +want: U32, +limit: Nat,
    shape: Bound.shape(depth, Packed.as_bits(dst)), hd: MNat.lt(depth, 31n),
    hl: MNat.le(limit, 1n+Nat.mul(Lemmas.pow2(depth), 4n)), hu: MNat.le(limit, Lemmas.pow2(32n)),
    hj: MNat.lt(U32.to_nat(j), 9n), end: MNat.lt(Nat.add(U32.to_nat(m), 9n), limit),
    old: {Packed.peek(dst, j) == want : U32}) ->
    {Packed.peek(Packed.copy(m, src, dst, 0, 9), j) == want : U32}:
  Equal.trans(U32, Packed.peek(Packed.copy(m, src, dst, 0, 9), j), Packed.peek(dst, j), want,
    AppendReads.copy.before(m, depth, src, dst, 9, j, limit, shape, hd, hl, hu, hj, end), old)
