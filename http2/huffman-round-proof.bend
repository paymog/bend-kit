import Base
import ./huffman.bend as Huff
import ./huffman-stream-proof.bend as Stream
import ./huffman-size-proof.bend as Size
import ./huffman-layout-proof.bend as Layout
import ./huffman-align-proof.bend as Align
import ./huffman-decode-proof.bend as Decode
import ./huffman-encode-loop.bend as Loop
import ./huffman-emission-proof.bend as Emit
import ./huffman-observe-proof.bend as Obs
import ./huffman-pad-proof.bend as Pad
import ./huffman-fold-proof.bend as Fold
import ./huffman-finish-proof.bend as Finish
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../bytes/put-proof.bend as Put
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def after(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, String>:
  match m:
    case None{}: None{}
    case Some{b}: Huff.decode(b)

def unbits(+s: String, +n: U32, +t: Tree.Tree<U32>, +p: Nat, +hp: MNat.lt(p, 8n), octets: Stream.Octets(s),
    bridge: {Huff.decode(Head.buf(n, t)) == Huff.decode.finish(Stream.consume(Decode.unpack(Wire.text(n, t)), Some{Huff.Decoder{0, 0, SNil{}}})) : Maybe<&2, String>},
    observed: {Decode.unpack(Wire.text(n, t)) == List.append(&2, U32, Stream.codes(s, Nil{}), Pad.ones(p, Nil{})) : List<&2, U32>}) ->
    {Huff.decode(Head.buf(n, t)) == Some{s} : Maybe<&2, String>}:
  %Equal.sym(Maybe<&2, String>, Huff.decode(Head.buf(n, t)), Huff.decode.finish(Stream.consume(Decode.unpack(Wire.text(n, t)), Some{Huff.Decoder{0, 0, SNil{}}})), bridge) :
    {_ == Some{s} : Maybe<&2, String>}
  %Equal.sym(List<&2, U32>, Decode.unpack(Wire.text(n, t)), List.append(&2, U32, Stream.codes(s, Nil{}), Pad.ones(p, Nil{})), observed) :
    {Huff.decode.finish(Stream.consume(_, Some{Huff.Decoder{0, 0, SNil{}}})) == Some{s} : Maybe<&2, String>}
  %Equal.sym(List<&2, U32>, List.append(&2, U32, Stream.codes(s, Nil{}), Pad.ones(p, Nil{})), Stream.codes(s, Pad.ones(p, Nil{})), Emit.append(s, Pad.ones(p, Nil{}))) :
    {Huff.decode.finish(Stream.consume(_, Some{Huff.Decoder{0, 0, SNil{}}})) == Some{s} : Maybe<&2, String>}
  %Equal.sym(List<&2, U32>, Pad.ones(p, Nil{}), Stream.emit(p, 127, Nil{}), Emit.padding(p, hp)) :
    {Huff.decode.finish(Stream.consume(Stream.codes(s, _), Some{Huff.Decoder{0, 0, SNil{}}})) == Some{s} : Maybe<&2, String>}
  Stream.round(s, p, octets, hp)

def read_written(+s: String, +n: U32, -out: Bytes.Bytes, +p: Nat, +lim: Nat, octets: Stream.Octets(s), hp: MNat.lt(p, 8n),
    safe: Wire.Bounded(n, lim), fits: MNat.le(lim, Lemmas.pow2(32n)),
    r: Obs.Written(out, n, List.append(&2, U32, Stream.codes(s, Nil{}), Pad.ones(p, Nil{})))) -> {Huff.decode(out) == Some{s} : Maybe<&2, String>}:
  (+t, (e, (can, bs))) = r
  %Equal.sym(Bytes.Bytes, out, Head.buf(n, t), e) : {Huff.decode(_) == Some{s} : Maybe<&2, String>}
  unbits(s, n, t, p, hp, octets, Decode.decoded(n, t, lim, can, safe, fits), bs)

def room0(+n: U32) -> Finish.Room(U32.to_nat(n), n, 0):
  MNat.add_zero(U32.to_nat(n))

def acc0(+s: String, +p: Nat, +n: U32, +bits: Nat, count: {bits == Size.count(s) : Nat},
    align: {Nat.add(bits, p) == Align.whole(U32.to_nat(n)) : Nat}) -> Loop.Acc(0n, Stream.codes(s, Nil{}), p, U32.to_nat(n)):
  +k = Size.count(s)
  +len = List.length(&2, U32, Stream.codes(s, Nil{}))
  %Equal.sym(Nat, len, Nat.add(k, 0n), Align.codes_len(s, Nil{})) : {Nat.add(_, p) == Align.whole(U32.to_nat(n)) : Nat}
  %Equal.sym(Nat, Nat.add(k, 0n), k, MNat.add_zero(k)) : {Nat.add(_, p) == Align.whole(U32.to_nat(n)) : Nat}
  %count : {Nat.add(_, p) == Align.whole(U32.to_nat(n)) : Nat}
  align

def run(+s: String, +n: U32, +p: Nat, +lim: Nat, +safe: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)),
    +hp: MNat.lt(p, 8n), can: Wire.Canon(n, Packed.alloc(n)),
    acc: Loop.Acc(0n, Stream.codes(s, Nil{}), p, U32.to_nat(n)), octets: Stream.Octets(s)) ->
    {Huff.decode(Huff.encode.finish(Huff.encode.go(s, Huff.Builder{Bytes.new(n), 0, 0, 0}))) == Some{s} : Maybe<&2, String>}:
  +t = Packed.alloc(n)
  %Hub.alloc.model(n) : {Huff.decode(Huff.encode.finish(Huff.encode.go(s, Huff.Builder{Bytes.Bytes{n, _}, 0, 0, 0}))) == Some{s} : Maybe<&2, String>}
  -initial = Finish.buffer(n, t, 0, 0, 0)
  -flat = Fold.fill(Stream.codes(s, Nil{}), initial)
  %Fold.blocks(s, Nil{}, initial) : {Huff.decode(Huff.encode.finish(_)) == Some{s} : Maybe<&2, String>}
  read_written(s, n, Huff.encode.finish(flat), p, lim, octets, hp, safe, fits,
    Loop.fill(Stream.codes(s, Nil{}), p, n, t, 0, 0, 0, 0n, U32.to_nat(n), lim, Emit.codes(s), acc, {==}, {==}, hp, safe, fits, can, room0(n)))

def run_fresh(+s: String, +n: U32, +p: Nat, +lim: Nat, +safe: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)),
    hp: MNat.lt(p, 8n), acc: Loop.Acc(0n, Stream.codes(s, Nil{}), p, U32.to_nat(n)), octets: Stream.Octets(s)) ->
    {Huff.decode(Huff.encode.finish(Huff.encode.go(s, Huff.Builder{Bytes.new(n), 0, 0, 0}))) == Some{s} : Maybe<&2, String>}:
  run(s, n, p, lim, safe, fits, hp, Put.alloc_canon(n, lim, safe, fits), acc, octets)

def ready(+s: String, +bits: U32, +n: U32, len: {n == Layout.length(bits) : U32},
    size: {Huff.size(s, 0) == Some{bits} : Maybe<&2, U32>},
    result: {Huff.decode(Huff.encode.finish(Huff.encode.go(s, Huff.Builder{Bytes.new(n), 0, 0, 0}))) == Some{s} : Maybe<&2, String>}) ->
    {after(Huff.encode(s)) == Some{s} : Maybe<&2, String>}:
  %Equal.sym(Maybe<&2, U32>, Huff.size(s, 0), Some{bits}, size) : {after(Huff.encode.ready(s, _)) == Some{s} : Maybe<&2, String>}
  %len : {Huff.decode(Huff.encode.finish(Huff.encode.go(s, Huff.Builder{Bytes.new(_), 0, 0, 0}))) == Some{s} : Maybe<&2, String>}
  result

def with_layout(+s: String, +bits: U32, +n: U32, +lim: Nat, +fits: MNat.le(lim, Lemmas.pow2(32n)), len: {n == Layout.length(bits) : U32},
    count: {U32.to_nat(bits) == Size.count(s) : Nat}, size: {Huff.size(s, 0) == Some{bits} : Maybe<&2, U32>}, octets: Stream.Octets(s),
    r: Layout.Layout(n, U32.to_nat(bits), lim)) -> {after(Huff.encode(s)) == Some{s} : Maybe<&2, String>}:
  (+p, (hp, (align, safe))) = r
  a : Loop.Acc(0n, Stream.codes(s, Nil{}), p, U32.to_nat(n)) = acc0(s, p, n, U32.to_nat(bits), count, align)
  proved : {Huff.decode(Huff.encode.finish(Huff.encode.go(s, Huff.Builder{Bytes.new(n), 0, 0, 0}))) == Some{s} : Maybe<&2, String>} =
    run_fresh(s, n, p, lim, safe, fits, hp, a, octets)
  ready(s, bits, n, len, size, proved)

def with_count(+s: String, +lim: Nat, small: MNat.lt(4n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)),
    tick: @w: U32 -> MNat.lt(U32.to_nat(w), lim), octets: Stream.Octets(s), measured: Size.Counted(s, 0)) ->
    {after(Huff.encode(s)) == Some{s} : Maybe<&2, String>}:
  (+bits, (sized, counted)) = measured
  +q = U32.shrn(bits, 3n)
  with_layout(s, bits, Layout.length(bits), lim, fits, {==}, counted, sized, octets,
    Layout.of_bits(bits, lim, small, tick(bits), h => Packed.add_one_nat(q, MNat.lt_of_lt_of_le(1n+U32.to_nat(q), lim, Lemmas.pow2(32n), h, fits))))

def cap_fits(+lim: Nat, lim_eq: {lim == Lemmas.pow2(32n) : Nat}) -> MNat.le(lim, Lemmas.pow2(32n)):
  %lim_eq : MNat.le(lim, _)
  MNat.le_refl(lim)

def clone_head(+c: U32, +t: String, +ok: MNat.lt(U32.to_nat(c), 256n), two: Stream.Octets(t) & Stream.Octets(t)) ->
    Stream.Octets(SCon{Chr{c}, t}) & Stream.Octets(SCon{Chr{c}, t}):
  (a, b) = two
  ((ok, a), (ok, b))

def clone(s: String, ok: Stream.Octets(s)) -> Stream.Octets(s) & Stream.Octets(s):
  match s:
    case SNil{}: (Unit{}, Unit{})
    case SCon{Chr{+c}, +t}:
      (head, tail) = ok
      clone_head(c, t, head, clone(t, tail))

def both(+s: String, +max: U32, +lim: Nat, small: MNat.lt(4n, lim), fits: MNat.le(lim, Lemmas.pow2(32n)),
    tick: @w: U32 -> MNat.lt(U32.to_nat(w), lim), two: Stream.Octets(s) & Stream.Octets(s),
    bound: Size.Bound(U32.to_nat(max), s, 0), eq: {max == 4294967295 : U32}) ->
    {after(Huff.encode(s)) == Some{s} : Maybe<&2, String>}:
  (decode_ok, encode_ok) = two
  with_count(s, lim, small, fits, tick, decode_ok, Size.size(s, 0, max, encode_ok, bound, eq))

def round(+s: String, +max: U32, ok: Stream.Octets(s), bound: Size.Bound(U32.to_nat(max), s, 0), eq: {max == 4294967295 : U32}) ->
    {after(Huff.encode(s)) == Some{s} : Maybe<&2, String>}:
  +lim = Lemmas.pow2(32n)
  both(s, max, lim, Lemmas.u32_to_nat_lt(4), cap_fits(lim, {==}), w => Lemmas.u32_to_nat_lt(w), clone(s, ok), bound, eq)
