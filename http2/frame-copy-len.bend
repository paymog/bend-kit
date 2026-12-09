# The copied header's length bytes are the length that was written.
import Base
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import ./frame-bytes-proof.bend as Wire
import ./frame-copy-peek.bend as Peek
import ./frame-len-header.bend as Read
import ./frame-header-proof.bend as Head
import ./frame-len-proof.bend as Len
import ./frame-round-proof.bend as Round
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def hub(+x: U32) -> {Local.b8(x) == Bytes.b8(x) : U32}:
  {==}

def byte(+m: U32, +j: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, +lim: Nat,
    +b: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(n)), +hj: MNat.lt(U32.to_nat(j), 9n),
    +want: U32, old: {Packed.peek(Round.t9(n, len, kind, flags, id), j) == Local.b8(want) : U32}) ->
    {Packed.peek(Packed.copy(m, src, Round.t9(n, len, kind, flags, id), 0, 9), j) == Bytes.b8(want) : U32}:
  Equal.trans(U32, Packed.peek(Packed.copy(m, src, Round.t9(n, len, kind, flags, id), 0, 9), j),
    Packed.peek(Round.t9(n, len, kind, flags, id), j), Bytes.b8(want),
    Peek.kept(m, j, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, hj),
    Equal.trans(U32, Packed.peek(Round.t9(n, len, kind, flags, id), j), Local.b8(want), Bytes.b8(want), old, hub(want)))

def read(+m: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, +lim: Nat,
    +b: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(n)),
    +nz: {U32.is_gt(len, 16777215) == False{} : Bool}) ->
    {Head.read(Packed.copy(m, src, Round.t9(n, len, kind, flags, id), 0, 9), 0, 3) == len : U32}:
  Read.header_len(Packed.copy(m, src, Round.t9(n, len, kind, flags, id), 0, 9), len,
    byte(m, 0, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, {==}, U32.shrn(len, 16n),
      Round.peek0(n, len, kind, flags, id, lim, b, fits, room)),
    byte(m, 1, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, {==}, U32.shrn(len, 8n),
      Round.peek1(n, len, kind, flags, id, lim, b, fits, room)),
    byte(m, 2, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, {==}, len,
      Round.peek2(n, len, kind, flags, id, lim, b, fits, room)),
    Len.shr24_zero(len, nz))
