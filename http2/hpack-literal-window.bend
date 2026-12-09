import Base
import ./hpack.bend as Hp
import ./hpack-cursor-span.bend as Span
import ./hpack-tag-window.bend as TagWindow
import ./hpack-literal-round.bend as Literal
import ./hpack-packed-literal.bend as Pack
import ./hpack-span-window.bend as Geometry
import ./hpack-piece-measure.bend as Piece
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def text(+huff: Bool, +count: U32, +p: Tree.Tree<U32>) -> String:
  Pack.length.text(huff, count) ++ Wire.text(count, p)

def advance(+a: String, +b: String, +i: U32) ->
    {TagWindow.next(a ++ b, i) == TagWindow.next(b, TagWindow.next(a, i)) : U32}:
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)) :
    {Packed.advance(_, i) == TagWindow.next(b, TagWindow.next(a, i)) : U32}
  Packed.advance_add(String.length(a), String.length(b), i)

def end(+a: String, +b: String, +count: U32, +n: U32, +i: U32, +limit: Nat,
    width: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(U32.to_nat(n), limit),
    len: {String.length(b) == U32.to_nat(count) : Nat},
    fit: MNat.le(Nat.add(String.length(b), U32.to_nat(TagWindow.next(a, i))), U32.to_nat(n))) ->
    {TagWindow.next(a ++ b, i) == U32.add(TagWindow.next(a, i), count) : U32}:
  %Equal.sym(U32, TagWindow.next(a ++ b, i), TagWindow.next(b, TagWindow.next(a, i)), advance(a, b, i)) :
    {_ == U32.add(TagWindow.next(a, i), count) : U32}
  Geometry.skip(n, TagWindow.next(a, i), count, b, limit, len, fit, bound, width)

def fit(+a: String, +b: String, +before: String, +after: String, +n: U32, +i: U32, +limit: Nat,
    +width: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(U32.to_nat(n), limit),
    start: {U32.to_nat(i) == String.length(before) : Nat},
    +size: {String.length(before ++ (a ++ (b ++ after))) == U32.to_nat(n) : Nat}) ->
    MNat.le(Nat.add(String.length(b), U32.to_nat(TagWindow.next(a, i))), U32.to_nat(n)):
  +pos = TagWindow.position(n, i, before, a, b ++ after, limit, width, bound, start, size)
  +same : {String.length((before ++ a) ++ (b ++ after)) == U32.to_nat(n) : Nat} = (
    %Equal.sym(String, (before ++ a) ++ (b ++ after), before ++ (a ++ (b ++ after)), Packed.append_assoc(before, a, b ++ after)) :
      {String.length(_) == U32.to_nat(n) : Nat}
    size)
  Geometry.fit(n, TagWindow.next(a, i), before ++ a, b, after, pos, same)

def read.end(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +s: String,
    end: {TagWindow.next(text(huff, count, p), i) == U32.add(Literal.after.length(huff, count, i), count) : U32},
    read: {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, U32.add(Literal.after.length(huff, count, i), count)), s)} : Maybe<&1, Hp.Cursor & String>}) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, TagWindow.next(text(huff, count, p), i)), s)} : Maybe<&1, Hp.Cursor & String>}:
  %Equal.sym(U32, TagWindow.next(text(huff, count, p), i), U32.add(Literal.after.length(huff, count, i), count), end) :
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, _), s)} : Maybe<&1, Hp.Cursor & String>}
  read

def offset(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +limit: Nat,
    +before: String, +after: String, +width: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(U32.to_nat(n), limit),
    start: {U32.to_nat(i) == String.length(before) : Nat},
    span: {Wire.text(n, t) == before ++ (Pack.length.text(huff, count) ++ (Wire.text(count, p) ++ after)) : String},
    block_size: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    body_size: {String.length(Wire.text(count, p)) == U32.to_nat(count) : Nat}) ->
    {TagWindow.next(text(huff, count, p), i) == U32.add(Literal.after.length(huff, count, i), count) : U32}:
  +a = Pack.length.text(huff, count)
  +b = Wire.text(count, p)
  end(a, b, count, n, i, limit, width, bound, body_size,
    fit(a, b, before, after, n, i, limit, width, bound, start, Literal.span.length(n, t, before ++ (a ++ (b ++ after)), span, block_size)))

def read(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +s: String, +limit: Nat,
    +before: String, +after: String, +block: Wire.Canon(n, t), +canon: Wire.Canon(count, p), +width: MNat.le(limit, Lemmas.pow2(32n)),
    +bound: Wire.Bounded(n, limit), +start: {U32.to_nat(i) == String.length(before) : Nat},
    +span: {Wire.text(n, t) == before ++ (Pack.length.text(huff, count) ++ (Wire.text(count, p) ++ after)) : String},
    decoded: {Hp.literal.decoded(huff, Head.buf(count, p)) == Some{s} : Maybe<&2, String>},
    reads: Packed.Reads(Pack.length.text(huff, count) ++ (Wire.text(count, p) ++ after), t, i)) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, TagWindow.next(text(huff, count, p), i)), s)} : Maybe<&1, Hp.Cursor & String>}:
  +small : MNat.lt(U32.to_nat(n), limit) =
    MNat.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), limit, MNat.le_add_right(U32.to_nat(n), 3n), bound)
  read.end(huff, count, n, t, i, p, s,
    offset(huff, count, n, t, i, p, limit, before, after, width, small, start, span, Piece.length.piece(n, t), Piece.length.piece(count, p)),
    Literal.in_block(huff, count, n, t, i, p, s, limit, before, after, block, canon, width, bound, start, span, decoded, reads))
