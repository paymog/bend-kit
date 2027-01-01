# Feed the written header's read-back proofs into the parser equation.
import Base
import ./frame-bytes-proof.bend as Wire
import ./frame-header-apply.bend as Apply
import ./http2.bend as H
import ./frame-header-proof.bend as Head
import ./frame-header-parse.bend as Parse
import ./frame-round-proof.bend as Round
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def read(+max: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +nz: {U32.is_gt(len, 16777215) == False{} : Bool},
    +kind_ok: {U32.is_gt(kind, 255) == False{} : Bool},
    +flags_ok: {U32.is_gt(flags, 255) == False{} : Bool}) ->
    {H.parse(max, Head.buf(n, Round.t9(n, len, kind, flags, id))) ==
      Head.header_dispatch(max, len, kind, flags, id, Head.buf(n, Round.t9(n, len, kind, flags, id))) : H.Decode}:
  Parse.parsed(max, n, len, kind, flags, id, Round.t9(n, len, kind, flags, id), room,
    Apply.read_len(n, len, kind, flags, id, lim, b, h, room, nz),
    Apply.read_kind(n, len, kind, flags, id, lim, b, h, room, kind_ok),
    Apply.read_flags(n, len, kind, flags, id, lim, b, h, room, flags_ok),
    Apply.read_id(n, len, kind, flags, id, lim, b, h, room))
