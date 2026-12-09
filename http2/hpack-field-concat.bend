import Base
import ./hpack-concat-layout.bend as Layout
import ./hpack-concat-model.bend as Model
import ./hpack-packed-literal.bend as Pack
import ./hpack-integer-piece.bend as Piece
import ./hpack-piece-measure.bend as Measure
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/buffer-proof.bend as Buffer
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def bound(+xs: Layout.Pieces(), +s: String, +limit: Nat,
    text: {Model.text(xs) == s : String},
    sum: {String.length(Model.text(xs)) == ByteLaws.total(Buffer.rl(xs)) : Nat},
    fits: MNat.lt(Nat.add(String.length(s), 3n), limit)) ->
    MNat.lt(Nat.add(ByteLaws.total(Buffer.rl(xs)), 3n), limit):
  %sum : MNat.lt(Nat.add(_, 3n), limit)
  %Equal.sym(String, Model.text(xs), s, text) : MNat.lt(Nat.add(String.length(_), 3n), limit)
  fits

def word(+xs: Layout.Pieces(), +s: String,
    text: {Model.text(xs) == s : String},
    packed: Piece.Piece(Bytes.concat(Layout.buffers(xs)), Model.text(xs))) ->
    Piece.Piece(Bytes.concat(Layout.buffers(xs)), s):
  %text : Piece.Piece(Bytes.concat(Layout.buffers(xs)), _)
  packed

def concat(+xs: Layout.Pieces(), +s: String, +limit: Nat, +text: {Model.text(xs) == s : String},
    fits: MNat.lt(Nat.add(String.length(s), 3n), limit), canonical: ByteLaws.all_canonical(Buffer.rl(xs)),
    width: MNat.le(limit, Lemmas.pow2(32n))) -> Piece.Piece(Bytes.concat(Layout.buffers(xs)), s):
  word(xs, s, text, Pack.concat(xs, limit, canonical, bound(xs, s, limit, text, Measure.length(xs), fits), width))
