# The overlay's 9-byte window is the source payload string.
# The two proofs stay in their own files: one def that calls both overflows
# the checker (bendlang/bend#1071).
import Base
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/copy-model.bend as Copy
import ../lemmas/array.bend as Tree
import ./frame-bytes-proof.bend as Wire
import ./frame-payload-proof.bend as Payload
import ./frame-payload-over.bend as Over
import ./frame-payload-win.bend as Win
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def text(+m: U32, +src_len: U32, +dst_len: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +limit: Nat,
    +cs: Wire.Canon(src_len, src), +cd: Wire.Canon(dst_len, dst),
    +ssize: Wire.Bounded(src_len, limit), +dsize: Wire.Bounded(dst_len, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +in_src: MNat.le(U32.to_nat(m), U32.to_nat(src_len)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(dst_len))) ->
    {Model.take_s(U32.to_nat(m), Lane.drop_s(9n, Model.bytes_of(Payload.laid_tree(m, src, dst)))) ==
      Model.take_s(U32.to_nat(m), Model.bytes_of(src)) : String}:
  Payload.joined(m, src, dst,
    Over.over(m, src_len, dst_len, src, dst, limit, cs, cd, ssize, dsize, fits, in_src, in_dst),
    Win.win(m, src_len, dst_len, src, dst, limit, cs, cd, ssize, dsize, fits, in_src, in_dst))
