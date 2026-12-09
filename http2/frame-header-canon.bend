# The written header tree is canonical. The last poke is separate from the
# earlier header proof so that file stays closed (bendlang/bend#1071).
import Base
import ../bytes/put-proof.bend as Put
import ../lemmas/array.bend as Tree
import ./frame-bytes-proof.bend as Wire
import ./frame-round-proof.bend as Round
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def header(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat,
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    Put.Canon(n, Round.t9(n, len, kind, flags, id)):
  Put.poke_canon(n, Round.t8(n, len, kind, flags, id), 5, U32.shrn(id, 24n),
    Round.c8(n, len, kind, flags, id, lim, b, h, room), Round.in_header(5, n, {==}, room), lim, b, h)
