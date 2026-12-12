import Base
import ./LAWS.bend as Laws
import ./parse-view-proof.bend as View
import ./mask-word-proof.bend as Mask
import ./mask-index-proof.bend as Index
import ./mask-lanes-proof.bend as Lane
import ./mask-address-proof.bend as Address
import ./mask-key-proof.bend as Key
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/ops-proof.bend as Ops
import ../bits/field-proof.bend as Field
import ../bytes/reverse-proof.bend as Reverse
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def depth(+n: U32) -> Nat:
  Local.depth(Local.words(n))

def masked_shape(+n: U32, +t: Tree.Tree<U32>, +key: U32, h: Bound.shape(depth(n), Packed.as_bits(t))) ->
    Bound.shape(depth(n), Packed.as_bits(Mask.masked_tree(n, t, key))):
  +d = depth(n)
  +w = U32.to_nat(Bytes.words(n))
  Mask.trim_shape(d, n, Mask.mask_tree(w, t, 0, key), Index.shape(w, d, t, 0, key, h))

def word_count(+n: U32, +lim: Nat, h: View.Bounded(n, lim), w: MNat.le(lim, Lemmas.pow2(32n))) ->
    MNat.le(U32.to_nat(n), Nat.mul(U32.to_nat(Bytes.words(n)), 4n)):
  %Equal.sym(Nat, U32.to_nat(Bytes.words(n)), Nat.div(Nat.add(U32.to_nat(n), 3n), 4n), Packed.words_nat(n, lim, h, w)) :
    MNat.le(U32.to_nat(n), Nat.mul(_, 4n))
  Packed.rounded_cover(U32.to_nat(n))

# Keep the size ceiling symbolic while deriving the address bound (bendlang/bend#1071).
def words_cap.of(+n: U32, +lim: Nat, +power: Nat, +b: View.Bounded(n, lim), +under: MNat.le(lim, power), +wide: MNat.le(power, Lemmas.pow2(32n)),
    e: {Nat.mul(Lemmas.pow2(30n), 4n) == power : Nat}, small: MNat.lt(Lemmas.pow2(30n), power)) ->
    MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(depth(n))):
  +k : Nat = Nat.add(U32.to_nat(n), 3n)
  +h : MNat.le(k, Nat.mul(Lemmas.pow2(30n), 4n)) = (
    %Equal.sym(Nat, Nat.mul(Lemmas.pow2(30n), 4n), power, e) : MNat.le(k, _)
    MNat.le_of_lt(k, power, MNat.lt_of_lt_of_le(k, lim, power, b, under)))
  +ew = Packed.words_nat(n, lim, b, MNat.le_trans(lim, power, Lemmas.pow2(32n), under, wide))
  +words : MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(30n)) = (
    %Equal.sym(Nat, U32.to_nat(Bytes.words(n)), Nat.div(k, 4n), ew) : MNat.le(_, Lemmas.pow2(30n))
    Packed.rounded_ceiling(U32.to_nat(n), Lemmas.pow2(30n), h))
  Ops.fst(MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(depth(n))), MNat.le(depth(n), 30n),
    Packed.depth_actual(Bytes.words(n), 30n, 2n, power, {==}, words, small, wide))

def words_cap(+n: U32, +lim: Nat, +b: View.Bounded(n, lim), wide: MNat.le(lim, Lemmas.pow2(32n))) ->
    MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(depth(n))):
  words_cap.of(n, lim, Lemmas.pow2(32n), b, wide, MNat.le_refl(Lemmas.pow2(32n)), Packed.pow2_four(30n), Field.pow2_lt(30n, 32n, {==}))


def xor_at(+n: U32, +t: Tree.Tree<U32>, +i: U32, +key: U32, +lim: Nat, +c: View.Canon(n, t),
    +b: View.Bounded(n, lim), +wide: MNat.le(lim, Lemmas.pow2(32n)), +inside: MNat.lt(U32.to_nat(i), U32.to_nat(n))) ->
    {Packed.peek(Mask.masked_tree(n, t, key), i) == U32.xor(Packed.peek(t, i), Laws.key.at(Laws.little(3n, key), Nat.mod(U32.to_nat(i), 4n))) : U32}:
  +d = depth(n)
  +nw = Bytes.words(n)
  +w = U32.to_nat(nw)
  +slot = Lane.slot(i)
  +at = Lane.offset(i)
  +stage = Mask.mask_tree(w, t, 0, key)
  +original = Tree.read(U32, t, slot)
  +kw = Laws.key.at(Laws.little(3n, key), Nat.mod(U32.to_nat(i), 4n))
  +small = Reverse.depth_of(n, lim, b, wide)
  +hd = MNat.lt_of_lt_of_le(d, 31n, 32n, small, {==})
  +slots = words_cap(n, lim, b, wide)
  +want = MNat.lt_of_lt_of_le(U32.to_nat(i), U32.to_nat(n), Nat.mul(w, 4n), inside, word_count(n, lim, b, wide))
  +h = Index.from_zero(slot, w, d, t, key, 1n+w, MNat.succ_le_of_lt(w, Lemmas.pow2(32n), Lemmas.u32_to_nat_lt(nw)), MNat.succ_le_succ(w, Lemmas.pow2(d), slots), hd, View.shape(n, t, c), Address.slot_inside(i, w, want), MNat.lt_succ_self(w))
  +trim = Address.trim(n, i, stage, d, hd, Index.shape(w, d, t, 0, key, View.shape(n, t, c)), Reverse.cap_of(n, lim, b, wide), inside)
  +pick = Key.key.at.of(i, key, Packed.lane_facts(i))
  %Equal.sym(U32, Packed.peek(Mask.masked_tree(n, t, key), i), Packed.peek(stage, i), trim) : {_ == U32.xor(Packed.peek(t, i), kw) : U32}
  %Equal.sym(U32, Tree.read(U32, stage, slot), U32.xor(original, key), h) : {Mask.lane(at, _) == U32.xor(Mask.lane(at, original), kw) : U32}
  %pick : {Mask.lane(at, U32.xor(original, key)) == U32.xor(Mask.lane(at, original), _) : U32}
  Mask.lane_xor(at, original, key)
