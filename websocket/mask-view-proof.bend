import Base
import ./pure.bend as WS
import ./LAWS.bend as Laws
import ./parse-view-proof.bend as View
import ./parse-prefix-proof.bend as Prefix
import ./parse-range-proof.bend as Range
import ./mask-word-proof.bend as Mask
import ./mask-octet-proof.bend as Octet
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def range(k: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +key: U32, +lim: Nat,
    +c: View.Canon(n, t), +b: View.Bounded(n, lim), +wide: MNat.le(lim, Lemmas.pow2(32n)),
    +room: MNat.le(Nat.add(k, U32.to_nat(i)), U32.to_nat(n))) ->
    {Prefix.range(k, Mask.masked_tree(n, t, key), i) == Laws.xmask(Prefix.range(k, t, i), U32.to_nat(i), Laws.little(3n, key)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      +j = U32.to_nat(i)
      +next = U32.add(i, 1)
      +e0 = Prefix.step.room(p, n, i, room)
      +step = Prefix.step.index(n, i, e0)
      +s = Mask.masked_tree(n, t, key)
      +key_list = Laws.little(3n, key)
      +x = Packed.peek(s, i)
      %Octet.xor_at(n, t, i, key, lim, c, b, wide, MNat.lt_of_succ_le(j, U32.to_nat(n), e0)) :
        {Con{x, Prefix.range(p, s, next)} == Con{_, Laws.xmask(Prefix.range(p, t, next), 1n+j, key_list)} : List<&2, U32>}
      %step : {Con{x, Prefix.range(p, s, next)} == Con{x, Laws.xmask(Prefix.range(p, t, next), _, key_list)} : List<&2, U32>}
      %range(p, n, t, next, key, lim, c, b, wide, Prefix.next.room(p, n, i, room, step)) :
        {Con{x, Prefix.range(p, s, next)} == Con{x, _} : List<&2, U32>}
      {==}

def full(+n: U32, +t: Tree.Tree<U32>, +key: U32, +lim: Nat, +c: View.Canon(n, t), +b: View.Bounded(n, lim), +wide: MNat.le(lim, Lemmas.pow2(32n))) ->
    {View.byte_view(WS.mask(key, View.buf(n, t))) == Laws.xmask(View.byte_view(View.buf(n, t)), 0n, Laws.little(3n, key)) : List<&2, U32>}:
  +d = Octet.depth(n)
  +k = U32.to_nat(n)
  +s = Mask.masked_tree(n, t, key)
  +key_list = Laws.little(3n, key)
  +right = Laws.xmask(View.byte_view(View.buf(n, t)), 0n, key_list)
  %Equal.sym(Bytes.Bytes, WS.mask(key, View.buf(n, t)), View.buf(n, s), Mask.mask_bridge(n, t, key)) : {View.byte_view(_) == right : List<&2, U32>}
  %Range.full.shaped(n, s, lim, b, wide, Bound.shape_copy(d, Packed.as_bits(s), Octet.masked_shape(n, t, key, View.shape(n, t, c)))) : {_ == right : List<&2, U32>}
  %Range.full.shaped(n, t, lim, b, wide, Bound.shape_copy(d, Packed.as_bits(t), View.shape(n, t, c))) :
    {Prefix.range(k, s, 0) == Laws.xmask(_, 0n, key_list) : List<&2, U32>}
  range(k, n, t, 0, key, lim, c, b, wide, (%MNat.add_zero_sym(k) : MNat.le(_, k); MNat.le_refl(k)))
