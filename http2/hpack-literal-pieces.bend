import Base
import ./hpack.bend as Hp
import ./hpack-concat-layout.bend as Layout
import ./hpack-concat-model.bend as Model
import ./hpack-piece-measure.bend as Measure
import ./hpack-literal-reader.bend as Read
import ./hpack-literal-window.bend as Literal
import ./hpack-literal-domain.bend as Domain
import ./hpack-wire-size.bend as Size
import ./hpack-field-encode.bend as Emit
import ./hpack-integer-piece.bend as Piece
import ./hpack-representation-wire.bend as Tag
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

type NamePiece is Data:
  IndexedName{}
  LiteralName{len: U32, tree: Tree.Tree<U32>}

def buffers(name: NamePiece) -> List<&1, Bytes.Bytes>:
  match name:
    case IndexedName{}: Nil{}
    case LiteralName{n, t}: [Head.buf(n, t)]

def pieces(name: NamePiece, +n: U32, t: Tree.Tree<U32>) -> Layout.Pieces():
  match name:
    case IndexedName{}: [(n, t)]
    case LiteralName{j, a}: [(j, a), (n, t)]

def canonical(name: NamePiece) -> Data:
  match name:
    case IndexedName{}: Unit
    case LiteralName{n, t}: Wire.Canon(n, t)

def observed(name: NamePiece, +s: String) -> Data:
  match name:
    case IndexedName{}: {s == SNil{} : String}
    case LiteralName{n, t}: {Wire.text(n, t) == s : String}

def layout(name: NamePiece, +n: U32, +t: Tree.Tree<U32>) ->
    {List.append(&1, Bytes.Bytes, buffers(name), [Head.buf(n, t)]) == Layout.buffers(pieces(name, n, t)) : List<&1, Bytes.Bytes>}:
  match name:
    case IndexedName{}: {==}
    case LiteralName{j, a}: {==}

def canonical.body(name: NamePiece, +n: U32, +t: Tree.Tree<U32>, a: canonical(name), b: Wire.Canon(n, t)) -> ByteLaws.all_canonical(Buffer.rl(pieces(name, n, t))):
  match name:
    case IndexedName{}: (b, Unit{})
    case LiteralName{j, v}: (a, (b, Unit{}))

def text.value(+n: U32, +t: Tree.Tree<U32>, +s: String, value: {Wire.text(n, t) == s : String}) -> {Model.text([(n, t)]) == s : String}:
  %Equal.sym(String, Wire.text(n, t) ++ SNil{}, Wire.text(n, t), Packed.append_nil(Wire.text(n, t))) : {_ == s : String}
  value

def text.body(name: NamePiece, +n: U32, +t: Tree.Tree<U32>, +a: String, +b: String,
    hn: observed(name, a), hv: {Wire.text(n, t) == b : String}) -> {Model.text(pieces(name, n, t)) == a ++ b : String}:
  match name:
    case IndexedName{}:
      %Equal.sym(String, a, SNil{}, hn) : {Model.text([(n, t)]) == _ ++ b : String}
      text.value(n, t, b, hv)
    case LiteralName{+j, +w}:
      Measure.text.cons(j, w, [(n, t)], a, b, hn, text.value(n, t, b, hv))

def Name(+index: U32, +huff: Bool, +n: String, +dec: Hp.State) -> Type:
  &s: String -> &part: NamePiece -> {Hp.name.parts(index, huff, n) == Some{buffers(part)} : Maybe<&1, List<&1, Bytes.Bytes>>} &
    (canonical(part) & (observed(part, s) & (MNat.le(String.length(s), Size.name(huff, n)) & Read.NameReader(s, index, dec, n))))

def name.hit(+index: U32, +huff: Bool, +name: String, +dec: Hp.State,
    nonzero: {U32.is_eq(index, 0) == False{} : Bool},
    read: Read.NameReader(SNil{}, index, dec, name)) -> Name(index, huff, name, dec):
  (SNil{}, (IndexedName{}, (Emit.name.hit(index, huff, name, nonzero), (Unit{}, ({==}, (MNat.zero_le(Size.name(huff, name)), read))))))

def value.reified(+huff: Bool, +s: String, -b: Bytes.Bytes, -out: Bytes.Bytes,
    encoded: {Hp.literal.encode(huff, s) == Some{b} : Maybe<&1, Bytes.Bytes>}, eq: {b == out : Bytes.Bytes}) ->
    {Hp.literal.encode(huff, s) == Some{out} : Maybe<&1, Bytes.Bytes>}:
  %eq : {Hp.literal.encode(huff, s) == Some{_} : Maybe<&1, Bytes.Bytes>}
  encoded

def name.miss.parts(+huff: Bool, +name: String, +dec: Hp.State, +s: String, +n: U32, +t: Tree.Tree<U32>,
    read: Read.NameReader(s, 0, dec, name),
    encoded: {Hp.literal.encode(huff, name) == Some{Head.buf(n, t)} : Maybe<&1, Bytes.Bytes>},
    upper: MNat.le(String.length(s), Size.name(huff, name)), canon: Wire.Canon(n, t), seen: {Wire.text(n, t) == s : String}) ->
    Name(0, huff, name, dec):
  (s, (LiteralName{n, t}, (Emit.name.miss(huff, name, Head.buf(n, t), encoded), (canon, (seen, (upper, read))))))

def name.miss.result(+huff: Bool, +name: String, +dec: Hp.State, +s: String,
    read: Read.NameReader(s, 0, dec, name), -b: Bytes.Bytes,
    encoded: {Hp.literal.encode(huff, name) == Some{b} : Maybe<&1, Bytes.Bytes>},
    upper: MNat.le(String.length(s), Size.name(huff, name)), piece: Piece.Piece(b, s)) -> Name(0, huff, name, dec):
  (+n, (+t, (output, (canon, observed)))) = piece
  name.miss.parts(huff, name, dec, s, n, t, read, value.reified(huff, name, b, Head.buf(n, t), encoded, output), upper, canon, observed)

def spelling.size(+huff: Bool, +s: String, +count: U32, +tree: Tree.Tree<U32>,
    known: {Size.name(huff, s) == Size.literal(huff, count) : Nat},
    width: {String.length(Literal.text(huff, count, tree)) == Size.literal(huff, count) : Nat}) ->
    MNat.le(String.length(Literal.text(huff, count, tree)), Size.name(huff, s)):
  %Equal.sym(Nat, String.length(Literal.text(huff, count, tree)), Size.literal(huff, count), width) : MNat.le(_, Size.name(huff, s))
  %Equal.sym(Nat, Size.name(huff, s), Size.literal(huff, count), known) : MNat.le(Size.literal(huff, count), _)
  MNat.le_refl(Size.literal(huff, count))

def name.miss(+huff: Bool, +name: String, +dec: Hp.State, packed: Domain.Encoded(huff, name)) -> Name(0, huff, name, dec):
  (+count, (+tree, (known, (size, (payload, (b, (encoded, piece))))))) = packed
  name.miss.result(huff, name, dec, Literal.text(huff, count, tree), Read.name.miss(huff, count, tree, name, dec, payload), b, encoded,
    spelling.size(huff, name, count, tree, known, size), piece)
