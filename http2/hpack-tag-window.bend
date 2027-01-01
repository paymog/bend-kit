import Base
import ./hpack.bend as Hp
import ./hpack-cursor-span.bend as Span
import ./hpack-integer-span.bend as Int
import ./hpack-integer-piece.bend as Piece
import ./hpack-representation-wire.bend as Tag
import ./hpack-span-window.bend as Window
import ./hpack-literal-round.bend as Literal
import ./frame-bytes-proof.bend as Wire
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def integer.from(+tag: Tag.Tag, +value: U32, +limit: Nat,
    room: MNat.lt(Nat.add(String.length(Tag.text(tag, value)), 3n), limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    octet: {U32.is_lt(Tag.prefix(tag), 256) == True{} : Bool} & {U32.is_lt(Tag.mask(tag), 256) == True{} : Bool}) ->
    Piece.Piece(Hp.integer.encode(Tag.prefix(tag), Tag.mask(tag), value), Tag.text(tag, value)):
  (p, m) = octet
  Piece.integer(Tag.small(tag, value), Tag.prefix(tag), Tag.mask(tag), value, limit, p, m, {==}, room, width)

def integer(+tag: Tag.Tag, +value: U32, +limit: Nat,
    room: MNat.lt(Nat.add(String.length(Tag.text(tag, value)), 3n), limit), width: MNat.le(limit, Lemmas.pow2(32n))) ->
    Piece.Piece(Hp.integer.encode(Tag.prefix(tag), Tag.mask(tag), value), Tag.text(tag, value)):
  integer.from(tag, value, limit, room, width, Tag.octet(tag))

def next(+s: String, +i: U32) -> U32:
  Packed.advance(String.length(s), i)

def read.split(+tag: Tag.Tag, +value: U32, +t: Tree.Tree<U32>, +n: U32, +i: U32, +limit: Nat,
    +before: String, +after: String, +width: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(U32.to_nat(n), limit),
    start: {U32.to_nat(i) == String.length(before) : Nat},
    span: {Wire.text(n, t) == before ++ (Tag.text(tag, value) ++ after) : String},
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    split: Packed.Reads(Tag.text(tag, value), t, i) & Packed.Reads(after, t, next(Tag.text(tag, value), i))) ->
    Int.Decodes(Tag.byte(tag, value), Tag.mask(tag), value, Span.at(t, n, i), Span.at(t, n, next(Tag.text(tag, value), i))):
  (head, rest) = split
  +s = Tag.text(tag, value)
  Tag.packed(tag, value, t, n, i, limit, bound, width, Window.fit(n, i, before, s, after, start,
    Literal.span.length(n, t, before ++ (s ++ after), span, total)), head)

def read(+tag: Tag.Tag, +value: U32, +t: Tree.Tree<U32>, +n: U32, +i: U32, +limit: Nat,
    +before: String, +after: String, +width: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(U32.to_nat(n), limit),
    start: {U32.to_nat(i) == String.length(before) : Nat},
    span: {Wire.text(n, t) == before ++ (Tag.text(tag, value) ++ after) : String},
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    reads: Packed.Reads(Tag.text(tag, value) ++ after, t, i)) ->
    Int.Decodes(Tag.byte(tag, value), Tag.mask(tag), value, Span.at(t, n, i), Span.at(t, n, next(Tag.text(tag, value), i))):
  read.split(tag, value, t, n, i, limit, before, after, width, bound, start, span, total,
    Span.split(Tag.text(tag, value), after, t, i, reads))

def prior(+n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +suffix: String) -> Type:
  {U32.to_nat(i) == String.length(before) : Nat} &
    ({Wire.text(n, t) == before ++ suffix : String} & Packed.Reads(suffix, t, i))

def rejoin(+s: String, +before: String, +piece: String, +after: String,
    span: {s == before ++ (piece ++ after) : String}) -> {s == (before ++ piece) ++ after : String}:
  %Equal.sym(String, (before ++ piece) ++ after, before ++ (piece ++ after), Packed.append_assoc(before, piece, after)) : {s == _ : String}
  span

def position(+n: U32, +i: U32, +before: String, +piece: String, +after: String, +limit: Nat,
    width: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(U32.to_nat(n), limit),
    +start: {U32.to_nat(i) == String.length(before) : Nat},
    size: {String.length(before ++ (piece ++ after)) == U32.to_nat(n) : Nat}) ->
    {U32.to_nat(next(piece, i)) == String.length(before ++ piece) : Nat}:
  Window.after.span(n, i, before, piece, limit, start, Window.fit(n, i, before, piece, after, start, size), bound, width)

def shift.result(+n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +piece: String, +after: String,
    pos: {U32.to_nat(next(piece, i)) == String.length(before ++ piece) : Nat},
    span: {Wire.text(n, t) == (before ++ piece) ++ after : String},
    rest: Packed.Reads(after, t, next(piece, i))) -> prior(n, t, next(piece, i), before ++ piece, after):
  (pos, (span, rest))

def shift(+n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +piece: String, +after: String, +limit: Nat,
    +width: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(U32.to_nat(n), limit),
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    start: {U32.to_nat(i) == String.length(before) : Nat},
    +span: {Wire.text(n, t) == before ++ (piece ++ after) : String},
    rest: Packed.Reads(after, t, next(piece, i))) ->
    prior(n, t, next(piece, i), before ++ piece, after):
  shift.result(n, t, i, before, piece, after,
    position(n, i, before, piece, after, limit, width, bound, start, Literal.span.length(n, t, before ++ (piece ++ after), span, total)),
    rejoin(Wire.text(n, t), before, piece, after, span), rest)

def advance.split(+n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +piece: String, +after: String, +limit: Nat,
    width: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(U32.to_nat(n), limit),
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    start: {U32.to_nat(i) == String.length(before) : Nat},
    span: {Wire.text(n, t) == before ++ (piece ++ after) : String},
    read: Packed.Reads(piece, t, i) & Packed.Reads(after, t, next(piece, i))) ->
    prior(n, t, next(piece, i), before ++ piece, after):
  (head, rest) = read
  shift(n, t, i, before, piece, after, limit, width, bound, total, start, span, rest)

def advance(+n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +piece: String, +after: String, +limit: Nat,
    width: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(U32.to_nat(n), limit),
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    input: prior(n, t, i, before, piece ++ after)) -> prior(n, t, next(piece, i), before ++ piece, after):
  (start, (span, reads)) = input
  rest = Span.split(piece, after, t, i, reads)
  advance.split(n, t, i, before, piece, after, limit, width, bound, total, start, span, rest)
