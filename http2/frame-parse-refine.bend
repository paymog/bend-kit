import Base
import ./http2.bend as H
import ./frame-buf.bend as Buf
import ./frame-buf-eq.bend as Trees
import ./frame-copy-fields.bend as Fields
import ./frame-copy-parse.bend as Parse
import ./frame-header-proof.bend as Head
import ./frame-round-proof.bend as Round
import ./frame-bytes-proof.bend as Wire
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def parsed(+max: U32, +len: U32, +n: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, +lim: Nat,
    +dst_bound: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    in_dst: MNat.le(9n+U32.to_nat(len), U32.to_nat(n)),
    len_ok: {U32.is_gt(len, 16777215) == False{} : Bool},
    kind_ok: {U32.is_gt(kind, 255) == False{} : Bool},
    flags_ok: {U32.is_gt(flags, 255) == False{} : Bool}) ->
    {H.parse(max, Head.buf(n, Packed.copy(len, src, Buf.t9(n, len, kind, flags, id), 0, 9))) ==
      Head.header_dispatch(max, len, kind, flags, id, Head.buf(n, Packed.copy(len, src, Buf.t9(n, len, kind, flags, id), 0, 9))) : H.Decode}:
  %Equal.sym(Tree.Tree<U32>, Buf.t9(n, len, kind, flags, id), Round.t9(n, len, kind, flags, id), Trees.t9_eq(n, len, kind, flags, id)) :
    {H.parse(max, Head.buf(n, Packed.copy(len, src, _, 0, 9))) ==
      Head.header_dispatch(max, len, kind, flags, id, Head.buf(n, Packed.copy(len, src, _, 0, 9))) : H.Decode}
  Parse.parsed(max, len, n, len, kind, flags, id, src, lim, dst_bound, fits, room, in_dst, len_ok, kind_ok, flags_ok)
