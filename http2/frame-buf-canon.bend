import Base
import ./frame-buf.bend as Buf
import ./frame-buf-eq.bend as Trees
import ./frame-bytes-proof.bend as Wire
import ./frame-header-canon.bend as Header
import ./frame-round-proof.bend as Round
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def canonical(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    bound: Wire.Bounded(n, lim), fits: MNat.le(lim, Lemmas.pow2(32n)), room: MNat.le(9n, U32.to_nat(n))) ->
    Wire.Canon(n, Buf.t9(n, len, kind, flags, id)):
  %Equal.sym(Tree.Tree<U32>, Buf.t9(n, len, kind, flags, id), Round.t9(n, len, kind, flags, id), Trees.t9_eq(n, len, kind, flags, id)) : Wire.Canon(n, _)
  Header.header(n, len, kind, flags, id, lim, bound, fits, room)
