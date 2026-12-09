import Base
import ./hpack.bend as Hp
import ./hpack-cursor-span.bend as Span
import ./hpack-tag-window.bend as Window
import ./hpack-span-window.bend as Geometry
import ./hpack-representation-wire.bend as Tag
import ./hpack-literal-round.bend as Literal
import ./hpack-literal-window.bend as Text
import ./hpack-packed-literal.bend as Pack
import ./hpack-integer-span.bend as Int
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def take.tag.split(+tag: Tag.Tag, +value: U32, +t: Tree.Tree<U32>, +n: U32, +i: U32, +limit: Nat,
    +before: String, +after: String, +width: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(U32.to_nat(n), limit),
    +start: {U32.to_nat(i) == String.length(before) : Nat},
    +span: {Wire.text(n, t) == before ++ (Tag.text(tag, value) ++ after) : String},
    +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    split: Packed.Reads(Tag.text(tag, value), t, i) & Packed.Reads(after, t, Window.next(Tag.text(tag, value), i))) ->
    Int.Decodes(Tag.byte(tag, value), Tag.mask(tag), value, Span.at(t, n, i), Span.at(t, n, Window.next(Tag.text(tag, value), i))) &
      Window.prior(n, t, Window.next(Tag.text(tag, value), i), before ++ Tag.text(tag, value), after):
  (head, rest) = split
  +s = Tag.text(tag, value)
  (Tag.packed(tag, value, t, n, i, limit, bound, width,
    Geometry.fit(n, i, before, s, after, start, Literal.span.length(n, t, before ++ (s ++ after), span, total)), head),
    Window.shift(n, t, i, before, s, after, limit, width, bound, total, start, span, rest))

def take.tag(+tag: Tag.Tag, +value: U32, +t: Tree.Tree<U32>, +n: U32, +i: U32, +limit: Nat,
    +before: String, +after: String, width: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(U32.to_nat(n), limit),
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    p: Window.prior(n, t, i, before, Tag.text(tag, value) ++ after)) ->
    Int.Decodes(Tag.byte(tag, value), Tag.mask(tag), value, Span.at(t, n, i), Span.at(t, n, Window.next(Tag.text(tag, value), i))) &
      Window.prior(n, t, Window.next(Tag.text(tag, value), i), before ++ Tag.text(tag, value), after):
  (start, (span, reads)) = p
  take.tag.split(tag, value, t, n, i, limit, before, after, width, bound, start, span, total,
    Span.split(Tag.text(tag, value), after, t, i, reads))

def reassociate(+w: String, +a: String, +b: String, +c: String, +d: String,
    span: {w == a ++ ((b ++ c) ++ d) : String}) -> {w == a ++ (b ++ (c ++ d)) : String}:
  %Packed.append_assoc(b, c, d) : {w == a ++ _ : String}
  span

def literal.header(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +s: String, +limit: Nat,
    +before: String, +after: String, block: Wire.Canon(n, t), canon: Wire.Canon(count, p), +width: MNat.le(limit, Lemmas.pow2(32n)),
    +bound: Wire.Bounded(n, limit), +start: {U32.to_nat(i) == String.length(before) : Nat},
    +span: {Wire.text(n, t) == before ++ (Pack.length.text(huff, count) ++ (Wire.text(count, p) ++ after)) : String},
    +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}, +payload_len: {String.length(Wire.text(count, p)) == U32.to_nat(count) : Nat},
    decoded: {Hp.literal.decoded(huff, Head.buf(count, p)) == Some{s} : Maybe<&2, String>},
    reads: Packed.Reads(Pack.length.text(huff, count), t, i)) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, Window.next(Text.text(huff, count, p), i)), s)} : Maybe<&1, Hp.Cursor & String>}:
  +small : MNat.lt(U32.to_nat(n), limit) = MNat.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), limit, MNat.le_add_right(U32.to_nat(n), 3n), bound)
  Text.read.end(huff, count, n, t, i, p, s,
    Text.offset(huff, count, n, t, i, p, limit, before, after, width, small, start, span, total, payload_len),
    Literal.read.geometry(huff, count, n, t, i, p, s, limit, before, after, block, canon, width, bound, start, span,
      total, payload_len, reads, decoded))

def head(+a: String, +b: String, +t: Tree.Tree<U32>, +i: U32,
    split: Packed.Reads(a, t, i) & Packed.Reads(b, t, Window.next(a, i))) -> Packed.Reads(a, t, i):
  (first, rest) = split
  first

def take.literal.split(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +s: String, +limit: Nat,
    +before: String, +after: String, block: Wire.Canon(n, t), canon: Wire.Canon(count, p), +width: MNat.le(limit, Lemmas.pow2(32n)),
    +bound: Wire.Bounded(n, limit), +start: {U32.to_nat(i) == String.length(before) : Nat},
    +span: {Wire.text(n, t) == before ++ (Text.text(huff, count, p) ++ after) : String},
    +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}, payload_len: {String.length(Wire.text(count, p)) == U32.to_nat(count) : Nat},
    decoded: {Hp.literal.decoded(huff, Head.buf(count, p)) == Some{s} : Maybe<&2, String>},
    split: Packed.Reads(Text.text(huff, count, p), t, i) & Packed.Reads(after, t, Window.next(Text.text(huff, count, p), i))) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, Window.next(Text.text(huff, count, p), i)), s)} : Maybe<&1, Hp.Cursor & String>} &
      Window.prior(n, t, Window.next(Text.text(huff, count, p), i), before ++ Text.text(huff, count, p), after):
  (piece, rest) = split
  +a = Pack.length.text(huff, count)
  +b = Wire.text(count, p)
  +small : MNat.lt(U32.to_nat(n), limit) = MNat.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), limit, MNat.le_add_right(U32.to_nat(n), 3n), bound)
  (literal.header(huff, count, n, t, i, p, s, limit, before, after, block, canon, width, bound, start,
    reassociate(Wire.text(n, t), before, a, b, after, span), total, payload_len, decoded, head(a, b, t, i, Span.split(a, b, t, i, piece))),
    Window.shift(n, t, i, before, Text.text(huff, count, p), after, limit, width, small, total, start, span, rest))

def take.literal(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +s: String, +limit: Nat,
    +before: String, +after: String, block: Wire.Canon(n, t), canon: Wire.Canon(count, p), width: MNat.le(limit, Lemmas.pow2(32n)),
    bound: Wire.Bounded(n, limit), total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    payload_len: {String.length(Wire.text(count, p)) == U32.to_nat(count) : Nat},
    decoded: {Hp.literal.decoded(huff, Head.buf(count, p)) == Some{s} : Maybe<&2, String>},
    prior: Window.prior(n, t, i, before, Text.text(huff, count, p) ++ after)) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, Window.next(Text.text(huff, count, p), i)), s)} : Maybe<&1, Hp.Cursor & String>} &
      Window.prior(n, t, Window.next(Text.text(huff, count, p), i), before ++ Text.text(huff, count, p), after):
  (start, (span, reads)) = prior
  take.literal.split(huff, count, n, t, i, p, s, limit, before, after, block, canon, width, bound, start, span, total, payload_len,
    decoded, Span.split(Text.text(huff, count, p), after, t, i, reads))
