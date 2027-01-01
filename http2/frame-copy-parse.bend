# Parsing a header with its payload copied on top dispatches to the written fields.
import Base
import ../lemmas/array.bend as Tree
import ./http2.bend as H
import ./frame-bytes-proof.bend as Wire
import ./frame-copy-fields.bend as Fields
import ./frame-copy-len.bend as LenRead
import ./frame-header-parse.bend as Parse
import ./frame-header-proof.bend as Head
import ./frame-round-proof.bend as Round
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def stream(+m: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, +lim: Nat,
    +b: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(n))) ->
    {Head.read(Fields.tree(m, n, len, kind, flags, id, src), 5, 4) == id : U32}:
  Fields.read_id(Fields.tree(m, n, len, kind, flags, id, src), id,
    LenRead.byte(m, 5, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, {==}, U32.shrn(id, 24n),
      Round.peek5(n, len, kind, flags, id)),
    LenRead.byte(m, 6, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, {==}, U32.shrn(id, 16n),
      Round.peek6(n, len, kind, flags, id, lim, b, fits, room)),
    LenRead.byte(m, 7, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, {==}, U32.shrn(id, 8n),
      Round.peek7(n, len, kind, flags, id, lim, b, fits, room)),
    LenRead.byte(m, 8, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, {==}, id,
      Round.peek8(n, len, kind, flags, id, lim, b, fits, room)))

def parsed(+max: U32, +m: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, +lim: Nat,
    +b: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(n)),
    +nz: {U32.is_gt(len, 16777215) == False{} : Bool},
    +kind_ok: {U32.is_gt(kind, 255) == False{} : Bool},
    +flags_ok: {U32.is_gt(flags, 255) == False{} : Bool}) ->
    {H.parse(max, Head.buf(n, Fields.tree(m, n, len, kind, flags, id, src))) ==
      Head.header_dispatch(max, len, kind, flags, id, Head.buf(n, Fields.tree(m, n, len, kind, flags, id, src))) : H.Decode}:
  Parse.parsed(max, n, len, kind, flags, id, Fields.tree(m, n, len, kind, flags, id, src), room,
    LenRead.read(m, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, nz),
    Fields.kind(m, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, kind_ok),
    Fields.flags(m, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, flags_ok),
    stream(m, n, len, kind, flags, id, src, lim, b, fits, room, in_dst))
