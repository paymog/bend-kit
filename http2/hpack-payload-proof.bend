import Base
import ./hpack.bend as Hp
import ./hpack-literal-proof.bend as Literal
import ./huffman.bend as Huff
import ./huffman-decode-proof.bend as Decode
import ./huffman-emission-proof.bend as Emit
import ./huffman-encode-loop.bend as Loop
import ./huffman-finish-proof.bend as Finish
import ./huffman-fold-proof.bend as Fold
import ./huffman-layout-proof.bend as Layout
import ./huffman-observe-proof.bend as Obs
import ./huffman-pad-proof.bend as Pad
import ./huffman-round-proof.bend as Round
import ./huffman-size-proof.bend as Size
import ./huffman-stream-proof.bend as Stream
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/put-proof.bend as Put
import ../bytes/reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Payload(+huff: Bool, +s: String, -encoded: Maybe<&1, Bytes.Bytes>) -> Type:
  &n: U32 -> &t: Tree.Tree<U32> -> {encoded == Some{Head.buf(n, t)} : Maybe<&1, Bytes.Bytes>} &
    (Wire.Canon(n, t) & {Hp.literal.decoded(huff, Head.buf(n, t)) == Some{s} : Maybe<&2, String>})

def raw.result(+s: String, +n: U32, +t: Tree.Tree<U32>,
    packed: {Bytes.from_string(s) == Head.buf(n, t) : Bytes.Bytes},
    valid: {Hp.literal.raw(s) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>},
    decoded: {Literal.after(False{}, Hp.literal.raw(s)) == Some{s} : Maybe<&2, String>},
    canonical: Wire.Canon(n, t)) -> Payload(False{}, s, Hp.literal.raw(s)):
  +known : {Hp.literal.raw(s) == Some{Head.buf(n, t)} : Maybe<&1, Bytes.Bytes>} = (
    %packed : {Hp.literal.raw(s) == Some{_} : Maybe<&1, Bytes.Bytes>}
    valid)
  (n, (t, (known, (canonical,
    (%known : {Literal.after(False{}, _) == Some{s} : Maybe<&2, String>}; decoded)))))

def raw.canonical(+s: String, +limit: Nat, +bound: MNat.lt(Nat.add(String.length(s), 3n), limit), +width: MNat.le(limit, Lemmas.pow2(32n)),
    packed: {Local.from_string(s) == Local.Bytes{Local.count(s, 0), Tree.reify(U32, Packed.from_string(s))} : Local.Bytes}) ->
    Wire.Canon(Local.count(s, 0), Packed.from_string(s)):
  %packed : {Local.canonical(_) == True{} : Bool}
  Reverse.canonical_from_string(s, limit, bound, width)

def raw.with_octets(+s: String, +limit: Nat, +bound: MNat.lt(Nat.add(String.length(s), 3n), limit), +width: MNat.le(limit, Lemmas.pow2(32n)),
    twice: Stream.Octets(s) & Stream.Octets(s)) -> Payload(False{}, s, Hp.literal.raw(s)):
  (enc, dec) = twice
  raw.result(s, Local.count(s, 0), Packed.from_string(s), Hub.from_string.tree(s), Literal.raw.encoded(s, Literal.raw.ok(s, enc)),
    Literal.raw(s, limit, dec, bound, width), raw.canonical(s, limit, bound, width, Packed.from_bridge(s)))

def raw(+s: String, +limit: Nat, bound: MNat.lt(Nat.add(String.length(s), 3n), limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    octets: Stream.Octets(s)) -> Payload(False{}, s, Hp.literal.raw(s)):
  raw.with_octets(s, limit, bound, width, Round.clone(s, octets))

def huffman.result(+s: String, +n: U32, -out: Bytes.Bytes, +p: Nat, +limit: Nat, octets: Stream.Octets(s), +pad: MNat.lt(p, 8n),
    safe: Wire.Bounded(n, limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    r: Obs.Written(out, n, List.append(&2, U32, Stream.codes(s, Nil{}), Pad.ones(p, Nil{})))) -> Payload(True{}, s, Some{out}):
  (+t, (eq, (+canonical, bits))) = r
  +decode = Decode.decoded(n, t, limit, canonical, safe, width)
  (n, (t, (Equal.cong(Bytes.Bytes, Maybe<&1, Bytes.Bytes>, b => Some{b}, out, Head.buf(n, t), eq),
    (canonical, Round.unbits(s, n, t, p, pad, octets, decode, bits)))))

def huffman.run(+s: String, +n: U32, +p: Nat, +limit: Nat, +safe: Wire.Bounded(n, limit), +width: MNat.le(limit, Lemmas.pow2(32n)),
    +pad: MNat.lt(p, 8n), acc: Loop.Acc(0n, Stream.codes(s, Nil{}), p, U32.to_nat(n)), octets: Stream.Octets(s)) ->
    Payload(True{}, s, Some{Huff.encode.finish(Huff.encode.go(s, Huff.Builder{Bytes.new(n), 0, 0, 0}))}):
  +t = Packed.alloc(n)
  %Hub.alloc.model(n) : Payload(True{}, s, Some{Huff.encode.finish(Huff.encode.go(s, Huff.Builder{Bytes.Bytes{n, _}, 0, 0, 0}))})
  -initial = Finish.buffer(n, t, 0, 0, 0)
  -flat = Fold.fill(Stream.codes(s, Nil{}), initial)
  %Fold.blocks(s, Nil{}, initial) : Payload(True{}, s, Some{Huff.encode.finish(_)})
  huffman.result(s, n, Huff.encode.finish(flat), p, limit, octets, pad, safe, width,
    Loop.fill(Stream.codes(s, Nil{}), p, n, t, 0, 0, 0, 0n, U32.to_nat(n), limit, Emit.codes(s), acc, {==}, {==}, pad, safe, width,
      Put.alloc_canon(n, limit, safe, width), Round.room0(n)))

def huffman.layout(+s: String, +bits: U32, +n: U32, +limit: Nat, width: MNat.le(limit, Lemmas.pow2(32n)), len: {n == Layout.length(bits) : U32},
    count: {U32.to_nat(bits) == Size.count(s) : Nat}, size: {Huff.size(s, 0) == Some{bits} : Maybe<&2, U32>}, octets: Stream.Octets(s),
    layout: Layout.Layout(n, U32.to_nat(bits), limit)) -> Payload(True{}, s, Huff.encode(s)):
  (+p, (pad, (align, safe))) = layout
  %Equal.sym(Maybe<&2, U32>, Huff.size(s, 0), Some{bits}, size) : Payload(True{}, s, Huff.encode.ready(s, _))
  %len : Payload(True{}, s, Some{Huff.encode.finish(Huff.encode.go(s, Huff.Builder{Bytes.new(_), 0, 0, 0}))})
  huffman.run(s, n, p, limit, safe, width, pad, Round.acc0(s, p, n, U32.to_nat(bits), count, align), octets)

def huffman.count(+s: String, +limit: Nat, small: MNat.lt(4n, limit), +width: MNat.le(limit, Lemmas.pow2(32n)),
    tick: @w: U32 -> MNat.lt(U32.to_nat(w), limit), octets: Stream.Octets(s), measured: Size.Counted(s, 0)) -> Payload(True{}, s, Huff.encode(s)):
  (+bits, (size, count)) = measured
  +q = U32.shrn(bits, 3n)
  huffman.layout(s, bits, Layout.length(bits), limit, width, {==}, count, size, octets,
    Layout.of_bits(bits, limit, small, tick(bits), h => Packed.add_one_nat(q, MNat.lt_of_lt_of_le(1n+U32.to_nat(q), limit, Lemmas.pow2(32n), h, width))))

def huffman.bound(+s: String, +max: U32, +limit: Nat, small: MNat.lt(4n, limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    tick: @w: U32 -> MNat.lt(U32.to_nat(w), limit), twice: Stream.Octets(s) & Stream.Octets(s),
    bound: Size.Bound(U32.to_nat(max), s, 0), eq: {max == 4294967295 : U32}) -> Payload(True{}, s, Huff.encode(s)):
  (dec, enc) = twice
  huffman.count(s, limit, small, width, tick, dec, Size.size(s, 0, max, enc, bound, eq))

def huffman(+s: String, bound: Size.Bound(U32.to_nat(4294967295), s, 0), octets: Stream.Octets(s)) -> Payload(True{}, s, Huff.encode(s)):
  +limit = Lemmas.pow2(32n)
  huffman.bound(s, 4294967295, limit, Lemmas.u32_to_nat_lt(4), Round.cap_fits(limit, {==}), w => Lemmas.u32_to_nat_lt(w), Round.clone(s, octets), bound, {==})
