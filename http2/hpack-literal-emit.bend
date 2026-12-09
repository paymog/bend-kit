import Base
import ./hpack.bend as Hp
import ./hpack-field-encode.bend as Emit
import ./hpack-field-concat.bend as Concat
import ./hpack-integer-piece.bend as Piece
import ./hpack-literal-reader.bend as Read
import ./hpack-literal-pieces.bend as Parts
import ./hpack-piece-measure.bend as Measure
import ./hpack-concat-layout.bend as Layout
import ./hpack-concat-model.bend as Model
import ./hpack-representation-wire.bend as Tag
import ./frame-header-proof.bend as Head
import ./frame-bytes-proof.bend as Wire
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# A modeled name can be empty (an index) or one emitted literal piece.
def cons(-a: Bytes.Bytes, -b: Bytes.Bytes, -xs: List<&1, Bytes.Bytes>, -ys: List<&1, Bytes.Bytes>,
    head: {a == b : Bytes.Bytes}, tail: {xs == ys : List<&1, Bytes.Bytes>}) -> {Con{a, xs} == Con{b, ys} : List<&1, Bytes.Bytes>}:
  %head : {Con{a, xs} == Con{_, ys} : List<&1, Bytes.Bytes>}
  %tail : {Con{a, xs} == Con{a, _} : List<&1, Bytes.Bytes>}
  {==}

def buffers(+i: U32, +prefix: U32, +mask: U32, +p: Parts.NamePiece, +h: U32, +w: Tree.Tree<U32>, +n: U32, +t: Tree.Tree<U32>,
    head: {Hp.integer.encode(prefix, mask, i) == Head.buf(h, w) : Bytes.Bytes}) ->
    {Con{Hp.integer.encode(prefix, mask, i), List.append(&1, Bytes.Bytes, Parts.buffers(p), [Head.buf(n, t)])} ==
      Layout.buffers(Con{(h, w), Parts.pieces(p, n, t)}) : List<&1, Bytes.Bytes>}:
  cons(Hp.integer.encode(prefix, mask, i), Head.buf(h, w), List.append(&1, Bytes.Bytes, Parts.buffers(p), [Head.buf(n, t)]),
    Layout.buffers(Parts.pieces(p, n, t)), head, Parts.layout(p, n, t))

def encoded.bytes(+i: U32, +prefix: U32, +mask: U32, +huff: Bool, +name: String, +value: String, -xs: List<&1, Bytes.Bytes>, -b: Bytes.Bytes,
    name_out: {Hp.name.parts(i, huff, name) == Some{xs} : Maybe<&1, List<&1, Bytes.Bytes>>},
    value_out: {Hp.literal.encode(huff, value) == Some{b} : Maybe<&1, Bytes.Bytes>}, -bs: List<&1, Bytes.Bytes>,
    layout: {Con{Hp.integer.encode(prefix, mask, i), List.append(&1, Bytes.Bytes, xs, [b])} == bs : List<&1, Bytes.Bytes>}) ->
    {Hp.encode.literal.bytes(i, prefix, mask, huff, name, value) == Some{Bytes.concat(bs)} : Maybe<&1, Bytes.Bytes>}:
  %layout : {Hp.encode.literal.bytes(i, prefix, mask, huff, name, value) == Some{Bytes.concat(_)} : Maybe<&1, Bytes.Bytes>}
  Emit.literal.bytes(i, prefix, mask, huff, name, value, xs, b, name_out, value_out)

def emitted(+mode: Read.LiteralMode, +i: U32, +huff: Bool, +n: String, +v: String, +st: Hp.State, -b: Bytes.Bytes,
    prefix: {Tag.prefix(Read.tag(mode)) == Emit.prefix(Tag.mode(Read.tag(mode))) : U32},
    mask: {Tag.mask(Read.tag(mode)) == Emit.mask(Tag.mode(Read.tag(mode))) : U32},
    index: {Hp.find.index(False{}, st, n, v) == i : U32},
    bytes: {Hp.encode.literal.bytes(i, Tag.prefix(Read.tag(mode)), Tag.mask(Read.tag(mode)), huff, n, v) == Some{b} : Maybe<&1, Bytes.Bytes>}) ->
    {Hp.encode.literal(Tag.mode(Read.tag(mode)), n, v, huff, st) ==
      Hp.encode.literal.done(U32.is_eq(Tag.mode(Read.tag(mode)), 0), Read.field(mode, n, v), st, b) : Maybe<&1, Hp.State & Bytes.Bytes>}:
  +m = Tag.mode(Read.tag(mode))
  Emit.literal(m, n, v, huff, st, b,
    (%Equal.sym(U32, Hp.find.index(False{}, st, n, v), i, index) : {Hp.encode.literal.bytes(_, Emit.prefix(m), Emit.mask(m), huff, n, v) == Some{b} : Maybe<&1, Bytes.Bytes>}
     %prefix : {Hp.encode.literal.bytes(i, _, Emit.mask(m), huff, n, v) == Some{b} : Maybe<&1, Bytes.Bytes>}
     %mask : {Hp.encode.literal.bytes(i, Tag.prefix(Read.tag(mode)), _, huff, n, v) == Some{b} : Maybe<&1, Bytes.Bytes>}
     bytes))

def tag.bits(mode: Read.LiteralMode) ->
    {Tag.prefix(Read.tag(mode)) == Emit.prefix(Tag.mode(Read.tag(mode))) : U32} &
    {Tag.mask(Read.tag(mode)) == Emit.mask(Tag.mode(Read.tag(mode))) : U32}:
  match mode:
    case Read.Insert{}: ({==}, {==})
    case Read.Plain{}: ({==}, {==})
    case Read.Never{}: ({==}, {==})

def finished(mode: Read.LiteralMode, +name: String, +value: String, +st: Hp.State, -b: Bytes.Bytes) ->
    {Hp.encode.literal.done(U32.is_eq(Tag.mode(Read.tag(mode)), 0), Read.field(mode, name, value), st, b) ==
      Some{(Read.next(mode, name, value, st), b)} : Maybe<&1, Hp.State & Bytes.Bytes>}:
  match mode:
    case Read.Insert{}: {==}
    case Read.Plain{}: {==}
    case Read.Never{}: {==}

def packed(+i: U32, +tag: Tag.Tag, +huff: Bool, +name: String, +value: String,
    +part: Parts.NamePiece, +a: String, +b: String, +h: U32, +w: Tree.Tree<U32>, +n: U32, +t: Tree.Tree<U32>, +limit: Nat,
    head: {Hp.integer.encode(Tag.prefix(tag), Tag.mask(tag), i) == Head.buf(h, w) : Bytes.Bytes},
    name_out: {Hp.name.parts(i, huff, name) == Some{Parts.buffers(part)} : Maybe<&1, List<&1, Bytes.Bytes>>},
    value_out: {Hp.literal.encode(huff, value) == Some{Head.buf(n, t)} : Maybe<&1, Bytes.Bytes>},
    ch: Wire.Canon(h, w), ca: Parts.canonical(part), cb: Wire.Canon(n, t), ho: {Wire.text(h, w) == Tag.text(tag, i) : String},
    ao: Parts.observed(part, a), bo: {Wire.text(n, t) == b : String}, width: MNat.le(limit, Lemmas.pow2(32n)),
    fits: MNat.lt(Nat.add(String.length(Tag.text(tag, i) ++ (a ++ b)), 3n), limit)) ->
    &data: Bytes.Bytes -> {Hp.encode.literal.bytes(i, Tag.prefix(tag), Tag.mask(tag), huff, name, value) == Some{data} : Maybe<&1, Bytes.Bytes>} &
      Piece.Piece(data, Tag.text(tag, i) ++ (a ++ b)):
  +tail = Parts.pieces(part, n, t)
  +xs : Layout.Pieces() = Con{(h, w), tail}
  +s = Tag.text(tag, i)
  out = Bytes.concat(Layout.buffers(xs))
  (out, (encoded.bytes(i, Tag.prefix(tag), Tag.mask(tag), huff, name, value, Parts.buffers(part), Head.buf(n, t), name_out, value_out, Layout.buffers(xs),
    buffers(i, Tag.prefix(tag), Tag.mask(tag), part, h, w, n, t, head)),
    Concat.concat(xs, s ++ (a ++ b), limit, Measure.text.cons(h, w, tail, s, a ++ b, ho, Parts.text.body(part, n, t, a, b, ao, bo)),
      fits, (ch, Parts.canonical.body(part, n, t, ca, cb)), width)))
