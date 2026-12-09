# Kind, flags, and stream of a copied header read back, then the parser dispatches to them.
import Base
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as PackedRead
import ../lemmas/array.bend as Tree
import ./http2.bend as H
import ./frame-bytes-proof.bend as Wire
import ./frame-copy-len.bend as LenRead
import ./frame-copy-peek.bend as Peek
import ./frame-header-parse.bend as Parse
import ./frame-header-proof.bend as Head
import ./frame-id-read.bend as Id
import ./frame-id-ugo.bend as Ugo
import ./frame-octet-proof.bend as Octet
import ./frame-round-proof.bend as Round
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def tree(+m: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>) -> Tree.Tree<U32>:
  Packed.copy(m, src, Round.t9(n, len, kind, flags, id), 0, 9)

def kind(+m: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, +lim: Nat,
    +b: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(n)),
    +small: {U32.is_gt(kind, 255) == False{} : Bool}) ->
    {Packed.peek(tree(m, n, len, kind, flags, id, src), 3) == kind : U32}:
  %Octet.octet(kind, small) : {Packed.peek(tree(m, n, len, kind, flags, id, src), 3) == _ : U32}
  LenRead.byte(m, 3, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, {==}, kind,
    Round.peek3(n, len, kind, flags, id, lim, b, fits, room))

def flags(+m: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, +lim: Nat,
    +b: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(n)),
    +small: {U32.is_gt(flags, 255) == False{} : Bool}) ->
    {Packed.peek(tree(m, n, len, kind, flags, id, src), 4) == flags : U32}:
  %Octet.octet(flags, small) : {Packed.peek(tree(m, n, len, kind, flags, id, src), 4) == _ : U32}
  LenRead.byte(m, 4, n, len, kind, flags, id, src, lim, b, fits, room, in_dst, {==}, flags,
    Round.peek4(n, len, kind, flags, id, lim, b, fits, room))

def read_id(+t: Tree.Tree<U32>, +id: U32,
    e5: {Packed.peek(t, 5) == Bytes.b8(U32.shrn(id, 24n)) : U32},
    e6: {Packed.peek(t, 6) == Bytes.b8(U32.shrn(id, 16n)) : U32},
    e7: {Packed.peek(t, 7) == Bytes.b8(U32.shrn(id, 8n)) : U32},
    e8: {Packed.peek(t, 8) == Bytes.b8(id) : U32}) ->
    {Head.read(t, 5, 4) == id : U32}:
  %Equal.sym(U32, Head.read(t, 5, 4), PackedRead.ugo(4n, t, 5, True{}, 0, Packed.peek(t, 5)), {==}) :
    {_ == id : U32}
  %Equal.sym(U32, PackedRead.ugo(4n, t, 5, True{}, 0, Packed.peek(t, 5)),
    Ugo.join4(Packed.peek(t, 5), Packed.peek(t, 6), Packed.peek(t, 7), Packed.peek(t, 8)), Ugo.ugo4(t)) :
    {_ == id : U32}
  %Equal.sym(U32, Packed.peek(t, 5), Bytes.b8(U32.shrn(id, 24n)), e5) :
    {Ugo.join4(_, Packed.peek(t, 6), Packed.peek(t, 7), Packed.peek(t, 8)) == id : U32}
  %Equal.sym(U32, Packed.peek(t, 6), Bytes.b8(U32.shrn(id, 16n)), e6) :
    {Ugo.join4(Bytes.b8(U32.shrn(id, 24n)), _, Packed.peek(t, 7), Packed.peek(t, 8)) == id : U32}
  %Equal.sym(U32, Packed.peek(t, 7), Bytes.b8(U32.shrn(id, 8n)), e7) :
    {Ugo.join4(Bytes.b8(U32.shrn(id, 24n)), Bytes.b8(U32.shrn(id, 16n)), _, Packed.peek(t, 8)) == id : U32}
  %Equal.sym(U32, Packed.peek(t, 8), Bytes.b8(id), e8) :
    {Ugo.join4(Bytes.b8(U32.shrn(id, 24n)), Bytes.b8(U32.shrn(id, 16n)), Bytes.b8(U32.shrn(id, 8n)), _) == id : U32}
  Id.id_back(id)
