import Base
import ./hpack.bend as Hp
import ./hpack-literal-domain.bend as Domain
import ./hpack-literal-pieces.bend as Parts
import ./hpack-literal-reader.bend as Read
import ./hpack-field-reader.bend as Reader
import ./hpack-literal-window.bend as Literal
import ./hpack-literal-emit.bend as Emit
import ./hpack-field-encode.bend as Encode
import ./hpack-field-pair.bend as Pair
import ./hpack-representation-wire.bend as Tag
import ./hpack-tag-window.bend as Window
import ./hpack-integer-piece.bend as Piece
import ./hpack-budgets.bend as Budget
import ./hpack-wire-size.bend as Size
import ./hpack-block-position.bend as Pos
import ./hpack-state-sync.bend as Sync
import ./hpack-table-modes.bend as Modes
import ./hpack-table-length.bend as Length
import ./frame-header-proof.bend as Head
import ./frame-bytes-proof.bend as Wire
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def later(mode: Read.LiteralMode, +n: String, +v: String, +enc: Hp.State, +dec: Hp.State,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}) -> Pair.Later(enc, Read.next(mode, n, v, enc), Read.next(mode, n, v, dec)):
  match mode:
    case Read.Insert{}:
      +f : Hp.Field = Hp.Field{n, v, 0}
      (Sync.insert(f, enc, dec, same), ((%Equal.sym(Bool, Hp.decode.ready(Hp.table.insert(f, dec)), Hp.decode.ready(dec), Sync.ready.insert(f, dec)) : {_ == True{} : Bool}; ready),
        (Length.insert(f, enc), modes => Modes.insert(f, enc, {==}, modes))))
    case Read.Plain{}: Pair.unchanged(enc, dec, same, ready)
    case Read.Never{}: Pair.unchanged(enc, dec, same, ready)

def Routed(+mode: Read.LiteralMode, +name: String, +value: String, +huff: Bool, +st: Hp.State) -> Data:
  {Hp.encode.field(Read.field(mode, name, value), huff, st) == Hp.encode.literal(Tag.mode(Read.tag(mode)), name, value, huff, st) : Maybe<&1, Hp.State & Bytes.Bytes>}

def FieldsOut(+mode: Read.LiteralMode, +name: String, +value: String, +huff: Bool, +st: Hp.State, -b: Bytes.Bytes) -> Data:
  {Hp.encode.field(Read.field(mode, name, value), huff, st) == Some{(Read.next(mode, name, value, st), b)} : Maybe<&1, Hp.State & Bytes.Bytes>}

def field.out(+mode: Read.LiteralMode, +index: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, -b: Bytes.Bytes,
    route: Routed(mode, n, v, huff, enc), find: {Hp.find.index(False{}, enc, n, v) == index : U32},
    bytes: {Hp.encode.literal.bytes(index, Tag.prefix(Read.tag(mode)), Tag.mask(Read.tag(mode)), huff, n, v) == Some{b} : Maybe<&1, Bytes.Bytes>},
    bits: {Tag.prefix(Read.tag(mode)) == Encode.prefix(Tag.mode(Read.tag(mode))) : U32} &
      {Tag.mask(Read.tag(mode)) == Encode.mask(Tag.mode(Read.tag(mode))) : U32}) -> FieldsOut(mode, n, v, huff, enc, b):
  (prefix, mask) = bits
  +m = Tag.mode(Read.tag(mode))
  %Equal.sym(Maybe<&1, Hp.State & Bytes.Bytes>, Hp.encode.field(Read.field(mode, n, v), huff, enc), Hp.encode.literal(m, n, v, huff, enc), route) :
    {_ == Some{(Read.next(mode, n, v, enc), b)} : Maybe<&1, Hp.State & Bytes.Bytes>}
  %Equal.sym(Maybe<&1, Hp.State & Bytes.Bytes>, Hp.encode.literal(m, n, v, huff, enc),
    Hp.encode.literal.done(U32.is_eq(m, 0), Read.field(mode, n, v), enc, b), Emit.emitted(mode, index, huff, n, v, enc, b, prefix, mask, find, bytes)) :
    {_ == Some{(Read.next(mode, n, v, enc), b)} : Maybe<&1, Hp.State & Bytes.Bytes>}
  Emit.finished(mode, n, v, enc, b)

def packet(+f: Hp.Field, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +en: Hp.State, +dn: Hp.State, +s: String, b: Bytes.Bytes,
    encoded: {Hp.encode.field(f, huff, enc) == Some{(en, b)} : Maybe<&1, Hp.State & Bytes.Bytes>},
    piece: Piece.Piece(b, s), after: Pair.Later(enc, en, dn), positive: MNat.lt(0n, String.length(s)),
    upper: MNat.le(String.length(s), Size.line(huff, f)), reader: @seen: Bool -> Reader.Reader(s, dec, dn, Some{f}, seen)) ->
    Pair.FieldPair(f, huff, enc, dec):
  (en, (dn, (s, (b, (encoded, (piece, (after, (positive, (upper, reader)))))))))

def assembled(+mode: Read.LiteralMode, +index: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State,
    +a: String, +count: U32, +p: Tree.Tree<U32>, +same: Pair.Same(enc, dec), +ready: {Hp.decode.ready(dec) == True{} : Bool},
    route: Routed(mode, n, v, huff, enc), find: {Hp.find.index(False{}, enc, n, v) == index : U32},
    upper: MNat.le(String.length(Tag.text(Read.tag(mode), index) ++ (a ++ Literal.text(huff, count, p))), Size.line(huff, Read.field(mode, n, v))),
    name: Read.NameReader(a, index, dec, n), payload: Read.Payload(huff, count, p, v),
    out: &data: Bytes.Bytes -> {Hp.encode.literal.bytes(index, Tag.prefix(Read.tag(mode)), Tag.mask(Read.tag(mode)), huff, n, v) == Some{data} : Maybe<&1, Bytes.Bytes>} &
      Piece.Piece(data, Tag.text(Read.tag(mode), index) ++ (a ++ Literal.text(huff, count, p)))) -> Pair.FieldPair(Read.field(mode, n, v), huff, enc, dec):
  (b, (encoded, piece)) = out
  +tag = Read.tag(mode)
  +body = a ++ Literal.text(huff, count, p)
  packet(Read.field(mode, n, v), huff, enc, dec, Read.next(mode, n, v, enc), Read.next(mode, n, v, dec), Tag.text(tag, index) ++ body, b,
    field.out(mode, index, n, v, huff, enc, b, route, find, encoded, Emit.tag.bits(mode)),
    piece, later(mode, n, v, enc, dec, same, ready), Pos.positive.append(Tag.text(tag, index), body, Pos.positive(tag, index)),
    upper, seen => Read.field.reader(mode, index, dec, n, v, seen, a, huff, count, p, ready, name, payload))

def part.value(+mode: Read.LiteralMode, +index: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State,
    +lim: Nat, +a: String, +part: Parts.NamePiece, +count: U32, +p: Tree.Tree<U32>, +q: U32, +t: Tree.Tree<U32>,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool},
    route: Routed(mode, n, v, huff, enc), find: {Hp.find.index(False{}, enc, n, v) == index : U32},
    width: MNat.le(lim, Lemmas.pow2(32n)), fit: MNat.lt(Nat.add(Size.line(huff, Read.field(mode, n, v)), 3n), lim),
    +upper: MNat.le(String.length(Tag.text(Read.tag(mode), index) ++ (a ++ Literal.text(huff, count, p))), Size.line(huff, Read.field(mode, n, v))),
    name: Read.NameReader(a, index, dec, n), payload: Read.Payload(huff, count, p, v),
    name_out: {Hp.name.parts(index, huff, n) == Some{Parts.buffers(part)} : Maybe<&1, List<&1, Bytes.Bytes>>},
    value_out: {Hp.literal.encode(huff, v) == Some{Head.buf(q, t)} : Maybe<&1, Bytes.Bytes>},
    nc: Parts.canonical(part), nt: Parts.observed(part, a), vc: Wire.Canon(q, t),
    vt: {Wire.text(q, t) == Literal.text(huff, count, p) : String},
    head: Piece.Piece(Hp.integer.encode(Tag.prefix(Read.tag(mode)), Tag.mask(Read.tag(mode)), index), Tag.text(Read.tag(mode), index))) ->
    Pair.FieldPair(Read.field(mode, n, v), huff, enc, dec):
  (+k, (+w, (encoded, (canon, seen)))) = head
  +tag = Read.tag(mode)
  +b = Literal.text(huff, count, p)
  +s = Tag.text(tag, index) ++ (a ++ b)
  assembled(mode, index, n, v, huff, enc, dec, a, count, p, same, ready, route, find, upper, name, payload,
    Emit.packed(index, tag, huff, n, v, part, a, b, k, w, q, t, lim, encoded, name_out, value_out, canon, nc, vc, seen, nt, vt, width,
      Size.room(String.length(s), Size.line(huff, Read.field(mode, n, v)), lim, upper, fit)))

def split.value(+mode: Read.LiteralMode, +index: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State,
    +lim: Nat, +a: String, +part: Parts.NamePiece, +count: U32, +p: Tree.Tree<U32>, -out: Bytes.Bytes,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool},
    route: Routed(mode, n, v, huff, enc), find: {Hp.find.index(False{}, enc, n, v) == index : U32},
    +width: MNat.le(lim, Lemmas.pow2(32n)), fit: MNat.lt(Nat.add(Size.line(huff, Read.field(mode, n, v)), 3n), lim), small: MNat.lt(9n, lim),
    aw: MNat.le(String.length(a), Size.name(huff, n)), bw: MNat.le(String.length(Literal.text(huff, count, p)), Size.name(huff, v)),
    name: Read.NameReader(a, index, dec, n), payload: Read.Payload(huff, count, p, v),
    name_out: {Hp.name.parts(index, huff, n) == Some{Parts.buffers(part)} : Maybe<&1, List<&1, Bytes.Bytes>>},
    value_out: {Hp.literal.encode(huff, v) == Some{out} : Maybe<&1, Bytes.Bytes>},
    nc: Parts.canonical(part), nt: Parts.observed(part, a), value: Piece.Piece(out, Literal.text(huff, count, p))) ->
    Pair.FieldPair(Read.field(mode, n, v), huff, enc, dec):
  (+q, (+t, (built, (vc, vt)))) = value
  +tag = Read.tag(mode)
  +b = Literal.text(huff, count, p)
  +v_out : {Hp.literal.encode(huff, v) == Some{Head.buf(q, t)} : Maybe<&1, Bytes.Bytes>} =
    (%built : {Hp.literal.encode(huff, v) == Some{_} : Maybe<&1, Bytes.Bytes>}; value_out)
  part.value(mode, index, n, v, huff, enc, dec, lim, a, part, count, p, q, t, same, ready, route, find, width, fit,
    Budget.join(Tag.text(tag, index), a ++ b, 6n, Nat.add(Size.name(huff, n), Size.name(huff, v)), Size.integer(tag, index),
      Budget.join(a, b, Size.name(huff, n), Size.name(huff, v), aw, bw)), name, payload, name_out, v_out, nc, nt, vc, vt,
    Window.integer(tag, index, lim, Size.prefix.room(tag, index, lim, small), width))

def parts(+mode: Read.LiteralMode, +index: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool},
    route: Routed(mode, n, v, huff, enc), find: {Hp.find.index(False{}, enc, n, v) == index : U32},
    width: MNat.le(lim, Lemmas.pow2(32n)), fit: MNat.lt(Nat.add(Size.line(huff, Read.field(mode, n, v)), 3n), lim), small: MNat.lt(9n, lim),
    name: Parts.Name(index, huff, n, dec), value: Domain.Encoded(huff, v)) -> Pair.FieldPair(Read.field(mode, n, v), huff, enc, dec):
  (+a, (+part, (name_out, (nc, (nt, (aw, rd)))))) = name
  (+count, (+p, (known, (size, (payload, (data, (value_out, value_piece))))))) = value
  split.value(mode, index, n, v, huff, enc, dec, lim, a, part, count, p, data, same, ready, route, find, width, fit, small, aw,
    Parts.spelling.size(huff, v, count, p, known, size), rd, payload, name_out, value_out, nc, nt, value_piece)
