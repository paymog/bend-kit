import Base
import ./hpack-preamble-proof.bend as Preamble
import ./hpack-preamble-decode.bend as Decode
import ./hpack-representation-wire.bend as Tag
import ./hpack-tag-window.bend as Window
import ./hpack-integer-piece.bend as Piece
import ./hpack-concat-layout.bend as Layout
import ./hpack-concat-model.bend as Model
import ./hpack-piece-measure.bend as Measure
import ./hpack-wire-size.bend as Size
import ./hpack-budgets.bend as Budget
import ./hpack-block-position.bend as Pos
import ./hpack-literal-emit.bend as Literal
import ./hpack.bend as Hp
import ./frame-header-proof.bend as Head
import ./frame-bytes-proof.bend as Wire
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/buffer-proof.bend as Buffer
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def max(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{n, tail}: 6n+max(tail)

def Updates(+xs: List<&2, U32>) -> Type:
  &pieces: Layout.Pieces() -> {Preamble.pieces(xs) == Layout.buffers(pieces) : List<&1, Bytes.Bytes>} &
    (({Model.text(pieces) == Decode.spell(xs) : String} & ByteLaws.all_canonical(Buffer.rl(pieces))) &
      (MNat.le(Decode.count(xs), String.length(Decode.spell(xs))) & MNat.le(String.length(Decode.spell(xs)), max(xs))))

def one(+size: U32, +xs: List<&2, U32>, +n: U32, +t: Tree.Tree<U32>,
    encoded: {Hp.integer.encode(32, 31, size) == Head.buf(n, t) : Bytes.Bytes},
    canon: Wire.Canon(n, t), written: {Wire.text(n, t) == Tag.text(Tag.Resize{}, size) : String}, rest: Updates(xs)) -> Updates(Con{size, xs}):
  (+pieces, (tail, ((spelling, canons), (min, max_tail)))) = rest
  +s = Tag.text(Tag.Resize{}, size)
  +r = Decode.spell(xs)
  (Con{(n, t), pieces}, (Literal.cons(Hp.integer.encode(32, 31, size), Head.buf(n, t), Preamble.pieces(xs), Layout.buffers(pieces), encoded, tail),
    ((Measure.text.cons(n, t, pieces, s, r, written, spelling), (canon, canons)),
      (Budget.length(s, r, 1n, Decode.count(xs), MNat.succ_le_of_lt(0n, String.length(s), Pos.positive(Tag.Resize{}, size)), min),
        Budget.join(s, r, 6n, max(xs), Size.integer(Tag.Resize{}, size), max_tail)))))

def with_int(+size: U32, +xs: List<&2, U32>, int: Piece.Piece(Hp.integer.encode(32, 31, size), Tag.text(Tag.Resize{}, size)), rest: Updates(xs)) -> Updates(Con{size, xs}):
  (+n, (+t, (encoded, (canon, written)))) = int
  one(size, xs, n, t, encoded, canon, written, rest)

def extend(+size: U32, +xs: List<&2, U32>, +limit: Nat, width: MNat.le(limit, Lemmas.pow2(32n)),
    rest: MNat.lt(Nat.add(max(xs), 3n), limit) -> Updates(xs), fit: MNat.lt(9n, limit) & MNat.lt(Nat.add(max(xs), 3n), limit)) -> Updates(Con{size, xs}):
  (small, remaining) = fit
  with_int(size, xs, Window.integer(Tag.Resize{}, size, limit, Size.prefix.room(Tag.Resize{}, size, limit, small), width), rest(remaining))

def emit(+xs: List<&2, U32>, +limit: Nat, +width: MNat.le(limit, Lemmas.pow2(32n)), fit: MNat.lt(Nat.add(max(xs), 3n), limit)) -> Updates(xs):
  match xs:
    case Nil{}: (Nil{}, ({==}, (({==}, Unit{}), ({==}, {==}))))
    case Con{+n, +tail}:
      extend(n, tail, limit, width, room => emit(tail, limit, width, room), Budget.add(6n, max(tail), limit, fit))
