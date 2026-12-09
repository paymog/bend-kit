import Base
import ./hpack.bend as Hp
import ./hpack-cursor-proof.bend as Cursor
import ./hpack-cursor-span.bend as Span
import ./hpack-integer-span.bend as Int
import ./hpack-packed-literal.bend as Literal
import ./hpack-literal-slice.bend as Slice
import ./hpack-span-window.bend as Geometry
import ./hpack-concat-reads.bend as Reads
import ./hpack-prefix-proof.bend as Prefix
import ./hpack-tag-proof.bend as Tag
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ../bytes/hub-proof.bend as Hub
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def prefix.low(huff: Bool) -> {U32.and(Literal.prefix(huff), 127) == 0 : U32}:
  match huff:
    case False{}: {==}
    case True{}: {==}

def prefix.huff(huff: Bool) -> {U32.is_ne(U32.and(Literal.prefix(huff), 128), 0) == huff : Bool}:
  match huff:
    case False{}: {==}
    case True{}: {==}

def flag(+huff: Bool, +small: Bool, +count: U32,
    low: {U32.and(Int.part(small, 127, count), 127) == Int.part(small, 127, count) : U32}) ->
    {U32.is_ne(U32.and(Int.first(small, Literal.prefix(huff), 127, count), 128), 0) == huff : Bool}:
  %Equal.sym(Bool, U32.is_ne(U32.and(Int.first(small, Literal.prefix(huff), 127, count), 128), 0), U32.is_ne(U32.and(Literal.prefix(huff), 128), 0),
    Tag.keep(Literal.prefix(huff), Int.part(small, 127, count), 127, 128, low, {==})) : {_ == huff : Bool}
  prefix.huff(huff)

def read(+huff: Bool, +count: U32, +byte: U32, +text: String, -start: Hp.Cursor, -payload: Hp.Cursor, -end: Hp.Cursor,
    flag: {U32.is_ne(U32.and(byte, 128), 0) == huff : Bool}, prefix: Int.Decodes(byte, 127, count, start, payload),
    body: {Hp.literal.bytes(huff, payload, count) == Some{(end, text)} : Maybe<&1, Hp.Cursor & String>}) ->
    {Hp.literal(start) == Some{(end, text)} : Maybe<&1, Hp.Cursor & String>}:
  (next, (head, length)) = prefix
  Cursor.literal.read(byte, count, text, start, next, payload, end, head, length,
    (%Equal.sym(Bool, U32.is_ne(U32.and(byte, 128), 0), huff, flag) : {Hp.literal.bytes(_, payload, count) == Some{(end, text)} : Maybe<&1, Hp.Cursor & String>}; body))

def header(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +limit: Nat,
    bound: MNat.lt(U32.to_nat(n), limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.le(Nat.add(String.length(Literal.length.text(huff, count)), U32.to_nat(i)), U32.to_nat(n)),
    span: Packed.Reads(Literal.length.text(huff, count), t, i)) ->
    Int.Decodes(Int.first(U32.is_lt(count, 127), Literal.prefix(huff), 127, count), 127, count, Span.at(t, n, i),
      Span.at(t, n, Packed.advance(String.length(Literal.length.text(huff, count)), i))):
  +small = U32.is_lt(count, 127)
  +p = Literal.prefix(huff)
  +part = Int.part(small, 127, count)
  Int.packed(small, p, 127, count, t, n, i, limit, {==},
    Prefix.masked(p, part, 127, prefix.low(huff), Tag.low(small, 7, 127, count, {==}, {==}, {==}, {==})), bound, width, room, span)

def after.length(+huff: Bool, +count: U32, +i: U32) -> U32:
  Packed.advance(String.length(Literal.length.text(huff, count)), i)

def round(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +text: String, +limit: Nat,
    width: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(U32.to_nat(n), limit),
    header_fit: MNat.le(Nat.add(String.length(Literal.length.text(huff, count)), U32.to_nat(i)), U32.to_nat(n)),
    bytes: Packed.Reads(Literal.length.text(huff, count), t, i),
    body: {Hp.literal.bytes(huff, Span.at(t, n, after.length(huff, count, i)), count) == Some{(Span.at(t, n, U32.add(after.length(huff, count, i), count)), text)} : Maybe<&1, Hp.Cursor & String>}) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, U32.add(after.length(huff, count, i), count)), text)} : Maybe<&1, Hp.Cursor & String>}:
  +small = U32.is_lt(count, 127)
  +next = after.length(huff, count, i)
  read(huff, count, Int.first(small, Literal.prefix(huff), 127, count), text, Span.at(t, n, i), Span.at(t, n, next), Span.at(t, n, U32.add(next, count)),
    flag(huff, small, count, Tag.low(small, 7, 127, count, {==}, {==}, {==}, {==})), header(huff, count, n, t, i, limit, bound, width, header_fit, bytes), body)

def read.result(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +text: String, +limit: Nat,
    +before: String, +after: String, block: Wire.Canon(n, t), canon: Wire.Canon(count, p), +width: MNat.le(limit, Lemmas.pow2(32n)),
    +bound: Wire.Bounded(n, limit), header_fit: MNat.le(Nat.add(String.length(Literal.length.text(huff, count)), U32.to_nat(i)), U32.to_nat(n)),
    payload_fit: MNat.le(Nat.add(U32.to_nat(after.length(huff, count, i)), U32.to_nat(count)), U32.to_nat(n)),
    payload_at: {U32.to_nat(after.length(huff, count, i)) == String.length(before ++ Literal.length.text(huff, count)) : Nat},
    payload_len: {U32.to_nat(count) == String.length(Wire.text(count, p)) : Nat},
    span: {Wire.text(n, t) == (before ++ Literal.length.text(huff, count)) ++ (Wire.text(count, p) ++ after) : String},
    prefix: Packed.Reads(Literal.length.text(huff, count), t, i),
    decoded: {Hp.literal.decoded(huff, Head.buf(count, p)) == Some{text} : Maybe<&2, String>}) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, U32.add(after.length(huff, count, i), count)), text)} : Maybe<&1, Hp.Cursor & String>}:
  +next = after.length(huff, count, i)
  +small = MNat.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), limit, MNat.le_add_right(U32.to_nat(n), 3n), bound)
  round(huff, count, n, t, i, text, limit, width, small, header_fit, prefix,
    Slice.round(huff, n, next, count, t, p, limit, text, before ++ Literal.length.text(huff, count), after,
      block, canon, bound, width, payload_fit, span, payload_at, payload_len, decoded))

def span.length(+n: U32, +t: Tree.Tree<U32>, +s: String,
    view: {Wire.text(n, t) == s : String}, count: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}) ->
    {String.length(s) == U32.to_nat(n) : Nat}:
  %view : {String.length(_) == U32.to_nat(n) : Nat}
  count

def read.geometry(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +text: String, +limit: Nat,
    +before: String, +after: String, block: Wire.Canon(n, t), canon: Wire.Canon(count, p), +width: MNat.le(limit, Lemmas.pow2(32n)),
    +bound: Wire.Bounded(n, limit), +start: {U32.to_nat(i) == String.length(before) : Nat},
    +span: {Wire.text(n, t) == before ++ (Literal.length.text(huff, count) ++ (Wire.text(count, p) ++ after)) : String},
    +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}, +payload_len: {String.length(Wire.text(count, p)) == U32.to_nat(count) : Nat},
    prefix: Packed.Reads(Literal.length.text(huff, count), t, i),
    decoded: {Hp.literal.decoded(huff, Head.buf(count, p)) == Some{text} : Maybe<&2, String>}) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, U32.add(after.length(huff, count, i), count)), text)} : Maybe<&1, Hp.Cursor & String>}:
  +hdr = Literal.length.text(huff, count)
  +body = Wire.text(count, p)
  +next = after.length(huff, count, i)
  +outer = before ++ (hdr ++ (body ++ after))
  +inner = (before ++ hdr) ++ (body ++ after)
  +shift : {Wire.text(n, t) == inner : String} = Equal.trans(String, Wire.text(n, t), outer, inner, span,
    Equal.sym(String, inner, outer, Packed.append_assoc(before, hdr, body ++ after)))
  +hdr_fit = Geometry.fit(n, i, before, hdr, body ++ after, start, span.length(n, t, outer, span, total))
  +small = MNat.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), limit, MNat.le_add_right(U32.to_nat(n), 3n), bound)
  +next_eq = Geometry.after.span(n, i, before, hdr, limit, start, hdr_fit, small, width)
  +body_fit = Geometry.fit(n, next, before ++ hdr, body, after, next_eq, span.length(n, t, inner, shift, total))
  read.result(huff, count, n, t, i, p, text, limit, before, after, block, canon, width, bound, hdr_fit,
    Geometry.fit.count(n, next, count, body, payload_len, body_fit), next_eq,
    Equal.sym(Nat, String.length(body), U32.to_nat(count), payload_len), shift, prefix, decoded)

def read.span(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +text: String, +limit: Nat,
    +before: String, +after: String, block: Wire.Canon(n, t), canon: Wire.Canon(count, p), width: MNat.le(limit, Lemmas.pow2(32n)),
    bound: Wire.Bounded(n, limit), start: {U32.to_nat(i) == String.length(before) : Nat},
    span: {Wire.text(n, t) == before ++ (Literal.length.text(huff, count) ++ (Wire.text(count, p) ++ after)) : String},
    decoded: {Hp.literal.decoded(huff, Head.buf(count, p)) == Some{text} : Maybe<&2, String>},
    reads: Packed.Reads(Literal.length.text(huff, count), t, i) & Packed.Reads(Wire.text(count, p) ++ after, t, after.length(huff, count, i))) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, U32.add(after.length(huff, count, i), count)), text)} : Maybe<&1, Hp.Cursor & String>}:
  (prefix, rest) = reads
  read.geometry(huff, count, n, t, i, p, text, limit, before, after, block, canon, width, bound, start, span,
    Reads.length(n, t, Hub.to_string.tree(n, t)), Reads.length(count, p, Hub.to_string.tree(count, p)), prefix, decoded)

def in_block(+huff: Bool, +count: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +p: Tree.Tree<U32>, +text: String, +limit: Nat,
    +before: String, +after: String, block: Wire.Canon(n, t), canon: Wire.Canon(count, p), width: MNat.le(limit, Lemmas.pow2(32n)),
    bound: Wire.Bounded(n, limit), start: {U32.to_nat(i) == String.length(before) : Nat},
    span: {Wire.text(n, t) == before ++ (Literal.length.text(huff, count) ++ (Wire.text(count, p) ++ after)) : String},
    decoded: {Hp.literal.decoded(huff, Head.buf(count, p)) == Some{text} : Maybe<&2, String>},
    reads: Packed.Reads(Literal.length.text(huff, count) ++ (Wire.text(count, p) ++ after), t, i)) ->
    {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, U32.add(after.length(huff, count, i), count)), text)} : Maybe<&1, Hp.Cursor & String>}:
  read.span(huff, count, n, t, i, p, text, limit, before, after, block, canon, width, bound, start, span, decoded,
    Span.split(Literal.length.text(huff, count), Wire.text(count, p) ++ after, t, i, reads))
