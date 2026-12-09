# A payload copy at offset 9 leaves each header byte unchanged.
import Base
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import ./frame-bytes-proof.bend as Wire
import ./frame-copy-proof.bend as Keep
import ./frame-header-canon.bend as Canon
import ./frame-round-proof.bend as Round
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def depth_lt(+n: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n))) ->
    MNat.lt(Local.depth(Local.words(n)), 32n):
  MNat.lt_trans(Local.depth(Local.words(n)), 31n, 32n, Reverse.depth_of(n, lim, b, fits), {==})

def span_le(+m: U32, +n: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(n))) ->
    MNat.le(Nat.add(U32.to_nat(m), 9n), Nat.mul(Lemmas.pow2(Local.depth(Local.words(n))), 4n)):
  MNat.le_trans(Nat.add(U32.to_nat(m), 9n), U32.to_nat(n), Nat.mul(Lemmas.pow2(Local.depth(Local.words(n))), 4n),
    (%MNat.add_comm(9n, U32.to_nat(m)) : MNat.le(_, U32.to_nat(n)); in_dst), Reverse.cap_of(n, lim, b, fits))

def limit_le(+m: U32, +n: U32, +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(n))) ->
    MNat.le(1n+Nat.add(U32.to_nat(m), 9n), Lemmas.pow2(32n)):
  MNat.succ_le_of_lt(Nat.add(U32.to_nat(m), 9n), Lemmas.pow2(32n),
    MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(m), 9n), U32.to_nat(n), Lemmas.pow2(32n),
      (%MNat.add_comm(9n, U32.to_nat(m)) : MNat.le(_, U32.to_nat(n)); in_dst), Lemmas.u32_to_nat_lt(n)))

def kept(+m: U32, +j: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, +lim: Nat,
    +b: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(n)), +hj: MNat.lt(U32.to_nat(j), 9n)) ->
    {Packed.peek(Packed.copy(m, src, Round.t9(n, len, kind, flags, id), 0, 9), j) ==
      Packed.peek(Round.t9(n, len, kind, flags, id), j) : U32}:
  +t = Round.t9(n, len, kind, flags, id)
  +span = Nat.add(U32.to_nat(m), 9n)
  Keep.kept(m, Local.depth(Local.words(n)), src, t, j, Packed.peek(t, j), 1n+span,
    Wire.shape(n, t, Canon.header(n, len, kind, flags, id, lim, b, fits, room)),
    depth_lt(n, lim, b, fits),
    MNat.succ_le_succ(span, Nat.mul(Lemmas.pow2(Local.depth(Local.words(n))), 4n), span_le(m, n, lim, b, fits, in_dst)),
    limit_le(m, n, in_dst), hj, MNat.lt_succ_self(span), {==})
