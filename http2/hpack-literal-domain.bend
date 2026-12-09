import Base
import ./hpack.bend as Hp
import ./hpack-packed-literal.bend as Pack
import ./hpack-payload-proof.bend as Payload
import ./hpack-wire-size.bend as Size
import ./hpack-piece-measure.bend as Measure
import ./hpack-integer-piece.bend as Piece
import ./huffman-size-proof.bend as HuffSize
import ./huffman-stream-proof.bend as Huff
import ./huffman-round-proof.bend as Round
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Fits(huff: Bool, +s: String, +limit: Nat, +cap: U32) -> Type:
  match huff:
    case True{}: HuffSize.Bound(U32.to_nat(cap), s, 0)
    case False{}: MNat.lt(Nat.add(String.length(s), 3n), limit)

def Admissible(+huff: Bool, +s: String, +limit: Nat, +cap: U32) -> Type:
  Huff.Octets(s) & Fits(huff, s, limit, cap)

def payload(huff: Bool, +s: String, +limit: Nat, +cap: U32, width: MNat.le(limit, Lemmas.pow2(32n)),
    eq: {cap == 4294967295 : U32}, input: Admissible(huff, s, limit, cap)) ->
    Payload.Payload(huff, s, Pack.payload.encode(huff, s)):
  match huff input:
    case True{} Tuple{octets, safe}:
      +full = Lemmas.pow2(32n)
      Payload.huffman.bound(s, cap, full, Lemmas.u32_to_nat_lt(4), Round.cap_fits(full, {==}), w => Lemmas.u32_to_nat_lt(w),
        Round.clone(s, octets), safe, eq)
    case False{} Tuple{octets, safe}: Payload.raw(s, limit, safe, width, octets)

def length(+huff: Bool, +count: U32, +tree: Tree.Tree<U32>,
    measured: {String.length(Wire.text(count, tree)) == U32.to_nat(count) : Nat}) ->
    {String.length(Pack.length.text(huff, count) ++ Wire.text(count, tree)) == Size.literal(huff, count) : Nat}:
  +a = Pack.length.text(huff, count)
  +b = Wire.text(count, tree)
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)) : {_ == Size.literal(huff, count) : Nat}
  %measured : {Nat.add(String.length(a), String.length(b)) == Nat.add(String.length(a), _) : Nat}
  {==}

def Encoded(+huff: Bool, +s: String) -> Type:
  &count: U32 -> &tree: Tree.Tree<U32> ->
    {Size.name(huff, s) == Size.literal(huff, count) : Nat} &
    ({String.length(Pack.length.text(huff, count) ++ Wire.text(count, tree)) == Size.literal(huff, count) : Nat} &
    ((Wire.Canon(count, tree) & {Hp.literal.decoded(huff, Head.buf(count, tree)) == Some{s} : Maybe<&2, String>}) &
      (&data: Bytes.Bytes -> {Hp.literal.encode(huff, s) == Some{data} : Maybe<&1, Bytes.Bytes>} &
        Piece.Piece(data, Pack.length.text(huff, count) ++ Wire.text(count, tree)))))

def observed(+huff: Bool, +s: String, +count: U32, +tree: Tree.Tree<U32>,
    emitted: {Pack.payload.encode(huff, s) == Some{Head.buf(count, tree)} : Maybe<&1, Bytes.Bytes>}) ->
    {Size.name(huff, s) == Size.literal(huff, count) : Nat}:
  %Equal.sym(Maybe<&1, Bytes.Bytes>, Pack.payload.encode(huff, s), Some{Head.buf(count, tree)}, emitted) :
    {Size.load(huff, _) == Size.literal(huff, count) : Nat}
  {==}

def packed(+huff: Bool, +s: String, -body: Bytes.Bytes,
    emitted: {Pack.payload.encode(huff, s) == Some{body} : Maybe<&1, Bytes.Bytes>}) ->
    {Hp.literal.encode(huff, s) == Some{Hp.literal.pack(body, huff)} : Maybe<&1, Bytes.Bytes>}:
  %Equal.sym(Maybe<&1, Bytes.Bytes>, Hp.literal.encode(huff, s), Maybe.map(&1, Bytes.Bytes, Bytes.Bytes, b => Hp.literal.pack(b, huff),
    Pack.payload.encode(huff, s)), Pack.encode.map(huff, s)) : {_ == Some{Hp.literal.pack(body, huff)} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Maybe<&1, Bytes.Bytes>, Pack.payload.encode(huff, s), Some{body}, emitted) :
    {Maybe.map(&1, Bytes.Bytes, Bytes.Bytes, b => Hp.literal.pack(b, huff), _) == Some{Hp.literal.pack(body, huff)} : Maybe<&1, Bytes.Bytes>}
  {==}

def result.pack(+huff: Bool, +s: String, +count: U32, +tree: Tree.Tree<U32>, +limit: Nat,
    +known: {Size.name(huff, s) == Size.literal(huff, count) : Nat},
    measured: {String.length(Pack.length.text(huff, count) ++ Wire.text(count, tree)) == Size.literal(huff, count) : Nat},
    canon: Wire.Canon(count, tree), decoded: {Hp.literal.decoded(huff, Head.buf(count, tree)) == Some{s} : Maybe<&2, String>},
    out: Bytes.Bytes, eq: {Hp.literal.encode(huff, s) == Some{out} : Maybe<&1, Bytes.Bytes>},
    p: Piece.Piece(out, Pack.length.text(huff, count) ++ Wire.text(count, tree))) -> Encoded(huff, s):
  (count, (tree, (known, (measured, ((canon, decoded), (out, (eq, p)))))))

def result(+huff: Bool, +s: String, +count: U32, +tree: Tree.Tree<U32>, +limit: Nat,
    +emitted: {Pack.payload.encode(huff, s) == Some{Head.buf(count, tree)} : Maybe<&1, Bytes.Bytes>},
    +canon: Wire.Canon(count, tree), decoded: {Hp.literal.decoded(huff, Head.buf(count, tree)) == Some{s} : Maybe<&2, String>},
    width: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(Nat.add(Size.name(huff, s), 3n), limit)) -> Encoded(huff, s):
  +known = observed(huff, s, count, tree, emitted)
  bound : Pack.PackFits(huff, count, limit) = (%known : MNat.lt(Nat.add(_, 3n), limit); room)
  result.pack(huff, s, count, tree, limit, known, length(huff, count, tree, Measure.length.piece(count, tree)), canon, decoded,
    Hp.literal.pack(Head.buf(count, tree), huff), packed(huff, s, Head.buf(count, tree), emitted), Pack.pack(huff, count, tree, limit, canon, bound, width))

def from(+huff: Bool, +s: String, +limit: Nat, width: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(Nat.add(Size.name(huff, s), 3n), limit),
    payload: Payload.Payload(huff, s, Pack.payload.encode(huff, s))) -> Encoded(huff, s):
  (+count, (+tree, (emitted, (canon, decoded)))) = payload
  result(huff, s, count, tree, limit, emitted, canon, decoded, width, room)

def encode(+huff: Bool, +s: String, +limit: Nat, +cap: U32, +width: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(Nat.add(Size.name(huff, s), 3n), limit), eq: {cap == 4294967295 : U32},
    input: Admissible(huff, s, limit, cap)) -> Encoded(huff, s):
  from(huff, s, limit, width, room, payload(huff, s, limit, cap, width, eq, input))
