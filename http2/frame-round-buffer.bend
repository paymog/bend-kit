import Base
import ./frame-bytes-proof.bend as Wire
import ./frame-copy-canon.bend as Copy
import ./frame-header-proof.bend as Head
import ./frame-payload-over.bend as Over
import ./frame-payload-proof.bend as Payload
import ./frame-payload-slice.bend as Slice
import ./frame-payload-text.bend as Text
import ./frame-window-proof.bend as Window
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def canonical(+len: U32, +n: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +lim: Nat,
    +cs: Wire.Canon(len, src), +cd: Wire.Canon(n, dst), +bs: Wire.Bounded(len, lim), +bd: Wire.Bounded(n, lim),
    +fits: MNat.le(lim, Lemmas.pow2(32n)), room: MNat.le(9n, U32.to_nat(n)),
    size: {U32.to_nat(n) == 9n+U32.to_nat(len) : Nat}, inside: MNat.le(9n+U32.to_nat(len), U32.to_nat(n))) ->
    Wire.Canon(n, Payload.laid_tree(len, src, dst)):
  Copy.from_overlay(len, n, src, dst, lim, cs, cd, bs, bd, fits, room, size,
    Over.over(len, len, n, src, dst, lim, cs, cd, bs, bd, fits, MNat.le_refl(U32.to_nat(len)), inside))

def slice(+len: U32, +n: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +lim: Nat,
    +cs: Wire.Canon(len, src), cd: Wire.Canon(n, dst), +co: Wire.Canon(n, Payload.laid_tree(len, src, dst)),
    +bs: Wire.Bounded(len, lim), +bd: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)),
    +inside: MNat.le(9n+U32.to_nat(len), U32.to_nat(n))) ->
    {Window.part(n, Payload.laid_tree(len, src, dst), 9, len) == Head.buf(len, src) : Bytes.Bytes}:
  +out = Payload.laid_tree(len, src, dst)
  ep = Text.text(len, len, n, src, dst, lim, cs, cd, bs, bd, fits, MNat.le_refl(U32.to_nat(len)), inside)
  Slice.equal(len, n, src, out, lim, cs, co, bs, bd, fits, Slice.text(len, n, src, out, lim, cs, co, bs, bd, fits, inside, ep))
