import Base
import ./hpack.bend as Hp
import ./hpack-concat-layout.bend as Concat
import ./hpack-concat-model.bend as Model
import ./hpack-concat-reads.bend as Reads
import ./hpack-integer-piece.bend as Piece
import ./hpack-integer-wire.bend as Int
import ./hpack-payload-proof.bend as Payload
import ./huffman.bend as Huff
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def pack.result(+xs: Concat.Pieces(),
    built: {Bytes.concat(Concat.buffers(xs)) == Concat.result(xs, Concat.total(xs, 0)) : Bytes.Bytes},
    facts: {Bytes.to_string(Concat.result(xs, Concat.total(xs, 0))) == Model.text(xs) : String} &
      {Wire.canonical(Hub.to_hub(Model.local.result(xs, Concat.total(xs, 0)))) == True{} : Bool}) ->
    Piece.Piece(Bytes.concat(Concat.buffers(xs)), Model.text(xs)):
  (text, canon) = facts
  +n = Concat.total(xs, 0)
  (n, (Concat.write(xs, Packed.alloc(n), 0), (built, (canon, text))))

def concat(+xs: Concat.Pieces(), +limit: Nat, canonical: ByteLaws.all_canonical(Buffer.rl(xs)),
    bound: MNat.lt(Nat.add(ByteLaws.total(Buffer.rl(xs)), 3n), limit), width: MNat.le(limit, Lemmas.pow2(32n))) ->
    Piece.Piece(Bytes.concat(Concat.buffers(xs)), Model.text(xs)):
  pack.result(xs, Concat.bridge(xs), Model.model(xs, limit, canonical, bound, width))

def prefix(huff: Bool) -> U32:
  Bool.pick(U32, huff, 128, 0)

def prefix.octet(+huff: Bool) -> {U32.is_lt(prefix(huff), 256) == True{} : Bool}:
  match huff:
    case False{}: {==}
    case True{}: {==}

def length.text(+huff: Bool, +n: U32) -> String:
  Int.text(U32.is_lt(n, 127), prefix(huff), 127, n)

def pieces(+n: U32, +t: Tree.Tree<U32>, +count: U32, +payload: Tree.Tree<U32>) -> Concat.Pieces():
  [(n, t), (count, payload)]

def pack.spelling(+n: U32, +t: Tree.Tree<U32>, +count: U32, +payload: Tree.Tree<U32>, +prefix: String,
    text: {Wire.text(n, t) == prefix : String}) ->
    {Model.text(pieces(n, t, count, payload)) == prefix ++ Wire.text(count, payload) : String}:
  %Equal.sym(String, Wire.text(n, t), prefix, text) : {_ ++ (Wire.text(count, payload) ++ "") == prefix ++ Wire.text(count, payload) : String}
  Equal.cong(String, String, s => prefix ++ s, Wire.text(count, payload) ++ "", Wire.text(count, payload), Packed.append_nil(Wire.text(count, payload)))

def pack.bound(+n: U32, +count: U32, +hdr: String, +limit: Nat,
    measured: {String.length(hdr) == U32.to_nat(n) : Nat},
    bound: MNat.lt(Nat.add(Nat.add(String.length(hdr), U32.to_nat(count)), 3n), limit)) ->
    MNat.lt(Nat.add(Nat.add(U32.to_nat(n), Nat.add(U32.to_nat(count), 0n)), 3n), limit):
  %Equal.sym(Nat, Nat.add(U32.to_nat(count), 0n), U32.to_nat(count), MNat.add_zero(U32.to_nat(count))) :
    MNat.lt(Nat.add(Nat.add(U32.to_nat(n), _), 3n), limit)
  %measured : MNat.lt(Nat.add(Nat.add(_, U32.to_nat(count)), 3n), limit)
  bound

def pack.measured(+n: U32, +t: Tree.Tree<U32>, +hdr: String,
    seen: {Wire.text(n, t) == hdr : String}, count: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}) ->
    {String.length(hdr) == U32.to_nat(n) : Nat}:
  %seen : {String.length(_) == U32.to_nat(n) : Nat}
  count

def pack.layout(+huff: Bool, +n: U32, +t: Tree.Tree<U32>, +count: U32, +payload: Tree.Tree<U32>,
    header: {Hp.integer.encode(prefix(huff), 127, count) == Head.buf(n, t) : Bytes.Bytes}) ->
    {Hp.literal.pack(Head.buf(count, payload), huff) == Bytes.concat(Concat.buffers(pieces(n, t, count, payload))) : Bytes.Bytes}:
  %Equal.sym(Bytes.Bytes, Hp.integer.encode(prefix(huff), 127, count), Head.buf(n, t), header) :
    {Bytes.concat([_, Head.buf(count, payload)]) == Bytes.concat(Concat.buffers(pieces(n, t, count, payload))) : Bytes.Bytes}
  {==}

def pack.apply(+huff: Bool, +n: U32, +t: Tree.Tree<U32>, +count: U32, +payload: Tree.Tree<U32>,
    assembled: {Hp.literal.pack(Head.buf(count, payload), huff) == Bytes.concat(Concat.buffers(pieces(n, t, count, payload))) : Bytes.Bytes},
    spelled: {Model.text(pieces(n, t, count, payload)) == length.text(huff, count) ++ Wire.text(count, payload) : String},
    piece: Piece.Piece(Bytes.concat(Concat.buffers(pieces(n, t, count, payload))), Model.text(pieces(n, t, count, payload)))) ->
    Piece.Piece(Hp.literal.pack(Head.buf(count, payload), huff), length.text(huff, count) ++ Wire.text(count, payload)):
  %Equal.sym(Bytes.Bytes, Hp.literal.pack(Head.buf(count, payload), huff), Bytes.concat(Concat.buffers(pieces(n, t, count, payload))), assembled) :
    Piece.Piece(_, length.text(huff, count) ++ Wire.text(count, payload))
  %spelled : Piece.Piece(Bytes.concat(Concat.buffers(pieces(n, t, count, payload))), _)
  piece

def pack.concat(+n: U32, +t: Tree.Tree<U32>, +count: U32, +payload: Tree.Tree<U32>, +hdr: String, +limit: Nat,
    canonical: Wire.Canon(n, t), valid: Wire.Canon(count, payload), measured: {String.length(hdr) == U32.to_nat(n) : Nat},
    bound: MNat.lt(Nat.add(Nat.add(String.length(hdr), U32.to_nat(count)), 3n), limit),
    width: MNat.le(limit, Lemmas.pow2(32n))) ->
    Piece.Piece(Bytes.concat(Concat.buffers(pieces(n, t, count, payload))), Model.text(pieces(n, t, count, payload))):
  concat(pieces(n, t, count, payload), limit, (canonical, (valid, Unit{})), pack.bound(n, count, hdr, limit, measured, bound), width)

def pack.with_count(+huff: Bool, +n: U32, +t: Tree.Tree<U32>, +count: U32, +payload: Tree.Tree<U32>, +limit: Nat,
    canonical: Wire.Canon(n, t), valid: Wire.Canon(count, payload),
    bound: MNat.lt(Nat.add(Nat.add(String.length(length.text(huff, count)), U32.to_nat(count)), 3n), limit),
    width: MNat.le(limit, Lemmas.pow2(32n)),
    emitted: {Hp.integer.encode(prefix(huff), 127, count) == Head.buf(n, t) : Bytes.Bytes},
    +seen: {Wire.text(n, t) == length.text(huff, count) : String}, read: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}) ->
    Piece.Piece(Hp.literal.pack(Head.buf(count, payload), huff), length.text(huff, count) ++ Wire.text(count, payload)):
  +hdr = length.text(huff, count)
  pack.apply(huff, n, t, count, payload, pack.layout(huff, n, t, count, payload, emitted),
    pack.spelling(n, t, count, payload, hdr, seen),
    pack.concat(n, t, count, payload, hdr, limit, canonical, valid, pack.measured(n, t, hdr, seen, read), bound, width))

def pack.from(+huff: Bool, +count: U32, +payload: Tree.Tree<U32>, +limit: Nat, valid: Wire.Canon(count, payload),
    bound: MNat.lt(Nat.add(Nat.add(String.length(length.text(huff, count)), U32.to_nat(count)), 3n), limit),
    width: MNat.le(limit, Lemmas.pow2(32n)), head: Piece.Piece(Hp.integer.encode(prefix(huff), 127, count), length.text(huff, count))) ->
    Piece.Piece(Hp.literal.pack(Head.buf(count, payload), huff), length.text(huff, count) ++ Wire.text(count, payload)):
  (+n, (+t, (emitted, (canonical, seen)))) = head
  pack.with_count(huff, n, t, count, payload, limit, canonical, valid, bound, width, emitted, seen,
    Reads.length(n, t, Hub.to_string.tree(n, t)))

def PackFits(+huff: Bool, +count: U32, +limit: Nat) -> Data:
  MNat.lt(Nat.add(Nat.add(String.length(length.text(huff, count)), U32.to_nat(count)), 3n), limit)

def header.room(+huff: Bool, +count: U32, +limit: Nat, bound: PackFits(huff, count, limit)) ->
    MNat.lt(Nat.add(String.length(length.text(huff, count)), 3n), limit):
  +n = String.length(length.text(huff, count))
  +m = Nat.add(n, U32.to_nat(count))
  MNat.lt_of_le_of_lt(Nat.add(n, 3n), Nat.add(m, 3n), limit, MNat.add_le_add_right(n, m, 3n, MNat.le_add_right(n, U32.to_nat(count))), bound)

def pack(+huff: Bool, +count: U32, +payload: Tree.Tree<U32>, +limit: Nat, valid: Wire.Canon(count, payload),
    +bound: PackFits(huff, count, limit), +width: MNat.le(limit, Lemmas.pow2(32n))) ->
    Piece.Piece(Hp.literal.pack(Head.buf(count, payload), huff), length.text(huff, count) ++ Wire.text(count, payload)):
  pack.from(huff, count, payload, limit, valid, bound, width,
    Piece.integer(U32.is_lt(count, 127), prefix(huff), 127, count, limit, prefix.octet(huff), {==}, {==}, header.room(huff, count, limit, bound), width))

def payload.encode(huff: Bool, s: String) -> Maybe<&1, Bytes.Bytes>:
  match huff:
    case False{}: Hp.literal.raw(s)
    case True{}: Huff.encode(s)

def Fits(+huff: Bool, +limit: Nat, payload: Maybe<&1, Bytes.Bytes>) -> Type:
  match payload:
    case None{}: Unit
    case Some{b}: PackFits(huff, Wire.size(b), limit)

def Encoded(+huff: Bool, +s: String, -m: Maybe<&1, Bytes.Bytes>) -> Type:
  &n: U32 -> &t: Tree.Tree<U32> ->
    (Wire.Canon(n, t) & {Hp.literal.decoded(huff, Head.buf(n, t)) == Some{s} : Maybe<&2, String>}) &
    (&m2: Bytes.Bytes -> {m == Some{m2} : Maybe<&1, Bytes.Bytes>} & Piece.Piece(m2, length.text(huff, n) ++ Wire.text(n, t)))

def encode.map(+huff: Bool, +s: String) ->
    {Hp.literal.encode(huff, s) == Maybe.map(&1, Bytes.Bytes, Bytes.Bytes, b => Hp.literal.pack(b, huff), payload.encode(huff, s)) : Maybe<&1, Bytes.Bytes>}:
  match huff:
    case False{}: {==}
    case True{}: {==}

def encode.from(+huff: Bool, +s: String, +limit: Nat, width: MNat.le(limit, Lemmas.pow2(32n)),
    fits: Fits(huff, limit, payload.encode(huff, s)), payload: Payload.Payload(huff, s, payload.encode(huff, s))) ->
    Encoded(huff, s, Hp.literal.encode(huff, s)):
  (+n, (+t, (+emitted, (+valid, decoded)))) = payload
  +bound : PackFits(huff, n, limit) = (%emitted : Fits(huff, limit, _); fits)
  %Equal.sym(Maybe<&1, Bytes.Bytes>, Hp.literal.encode(huff, s), Maybe.map(&1, Bytes.Bytes, Bytes.Bytes, b => Hp.literal.pack(b, huff), payload.encode(huff, s)),
    encode.map(huff, s)) : Encoded(huff, s, _)
  %Equal.sym(Maybe<&1, Bytes.Bytes>, payload.encode(huff, s), Some{Head.buf(n, t)}, emitted) :
    Encoded(huff, s, Maybe.map(&1, Bytes.Bytes, Bytes.Bytes, b => Hp.literal.pack(b, huff), _))
  (n, (t, ((valid, decoded), (Hp.literal.pack(Head.buf(n, t), huff), ({==}, pack(huff, n, t, limit, valid, bound, width))))))
