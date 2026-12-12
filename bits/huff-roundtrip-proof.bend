import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./LAWS.bend as Laws
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-cursors-proof.bend as C
import ./huff-decode-sequence-proof.bend as Seq
import ./huff-encoding-proof.bend as Meta
import ./huff-lookup-plan-proof.bend as Look
import ./huff-lookup-tape-proof.bend as Tape
import ./huff-native-ready-proof.bend as Native
import ./huff-roundtrip-input.bend as Input
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-writer-format-proof.bend as Format
import ./huff-span-bound-proof.bend as Span
import ./huff-writer-sequence-proof.bend as Model
import ./huff-writer-wire-proof.bend as Wire
import ./position-proof.bend as Pos
import ./prefix-proof.bend as P
import ./writer-proof.bend as W

def room_at_start(+p: Nat, +n: Nat, +limit: Nat, zero: {p == 0n : Nat}, room: N.lt(Nat.add(n, 31n), limit)) ->
    N.lt(Nat.add(Nat.add(p, n), 31n), limit):
  %Equal.sym(Nat, p, 0n, zero) : N.lt(Nat.add(Nat.add(_, n), 31n), limit)
  room

def Output() -> Data:
  List<&2, Maybe<&2, U32>>

def round(+msb: Bool, +xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +cursor: A.Tree,
    +limit: Nat, +cap: Nat, +fuel_cap: Nat, +ptr: {L.pow2(U32.to_nat(27)) == cap : Nat}, +fuel: {L.pow2(16n) == fuel_cap : Nat},
    +valid: Valid.Valid<xs, cursor, limit>, +plan: {C.ordered(xs, cursor) == es : List<&2, B.Encoding>},
    +room: N.lt(Nat.add(Seq.span(es), 31n), L.pow2(35n)), +fmt: Wire.Format(es), fit: Tape.Fits(es)) ->
    {Laws.dec(List.length(&2, B.Encoding, es), B.Huff.from_codes(msb, xs), B.Writer.finish(Laws.enc.puts(es, msb, B.Writer.new()))) == Seq.outputs(es, Nil{}) : Output()}:
  +max = B.lens.max(xs, 0)
  +table = Tape.native_table(msb, xs, cursor)
  +root = Look.root(table)
  +sub = Look.sub(table)
  +t = P.image(Model.model(msb, es))
  +count = List.length(&2, B.Encoding, es)
  +out = Seq.outputs(es, Nil{})
  +n = Seq.span(es)
  -h : Maybe<&1, B.Huff> = Some{Seq.box(msb, max, root, sub)}
  %Equal.sym(Maybe<&1, B.Huff>, B.Huff.from_codes(msb, xs), h, Native.decoder(msb, xs, cursor, limit, valid)) :
    {Laws.dec(count, _, B.Writer.finish(Laws.enc.puts(es, msb, B.Writer.new()))) == out : Output()}
  %Equal.sym(Bytes.Bytes, B.Writer.finish(Laws.enc.puts(es, msb, B.Writer.new())), Bytes.Bytes{Pos.finish_bytes(n), A.build(t)}, Model.written(msb, es, Format.widths(es, fmt))) :
    {Laws.dec(count, h, _) == out : Output()}
  Seq.finish(es, msb, max, t, root, sub, N.lt_of_le_of_lt(Nat.add(n, 7n), Nat.add(n, 31n), L.pow2(35n), N.add_le_add_left(7n, 31n, n, {==}), room),
    Tape.run(es, Nil{}, xs, cursor, msb, t, 0n, limit, cap, fuel_cap, ptr, fuel, valid, plan,
      Wire.wire(es, msb, W.new(), L.pow2(35n), N.le_refl(L.pow2(35n)), W.new_valid(msb), fmt,
        room_at_start(W.position(W.new()), n, L.pow2(35n), {==}, room)), fit))

def assembled(+msb: Bool, +lens: List<&2, U32>, +es: List<&2, B.Encoding>, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    +ptr: {L.pow2(U32.to_nat(27)) == cap : Nat}, +fuel: {L.pow2(16n) == fuel_cap : Nat},
    +encoded: {B.Huff.encode_lens(lens) == Some{es} : Maybe<&2, List<&2, B.Encoding>>},
    +room: N.lt(Nat.add(Seq.span(es), 31n), L.pow2(35n)), fits: Input.FitsCodes(Meta.select(B.codes(lens, 0), Nil{})),
    accepted: Native.Accepted<B.codes(lens, 0), es, limit>) ->
    {Laws.enc.roundtrip(msb, lens) == Input.symbols(Meta.select(B.codes(lens, 0), Nil{}), Nil{}) : Output()}:
  Native.EncoderReady{+c, +valid, +plan} = accepted
  +xs = B.codes(lens, 0)
  +target = Meta.select(xs, Nil{})
  +fs = Meta.metadata(es)
  +selected = Native.selected(xs, es, encoded)
  %Equal.sym(Maybe<&2, List<&2, B.Encoding>>, B.Huff.encode_lens(lens), Some{es}, encoded) :
    {Laws.enc.roundtrip.codes(_, msb, lens) == Input.symbols(target, Nil{}) : Output()}
  %selected : {Laws.enc.roundtrip.codes(Some{es}, msb, lens) == Input.symbols(_, Nil{}) : Output()}
  %Native.output(es, Nil{}) : {Laws.enc.roundtrip.codes(Some{es}, msb, lens) == _ : Output()}
  round(msb, xs, es, c, limit, cap, fuel_cap, ptr, fuel, valid, plan, room, Format.plan(es, Nil{}, xs, c, limit, valid, plan),
    Native.fits(es, (%Equal.sym(List<&2, B.Code>, fs, target, selected) : Input.FitsCodes(_); fits)))

def bounded(+msb: Bool, +lens: List<&2, U32>, +es: List<&2, B.Encoding>, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    +ptr: {L.pow2(U32.to_nat(27)) == cap : Nat}, +fuel: {L.pow2(16n) == fuel_cap : Nat},
    +encoded: {B.Huff.encode_lens(lens) == Some{es} : Maybe<&2, List<&2, B.Encoding>>},
    fits: Input.FitsCodes(Meta.select(B.codes(lens, 0), Nil{})), +accepted: Native.Accepted<B.codes(lens, 0), es, limit>) ->
    {Laws.enc.roundtrip(msb, lens) == Input.symbols(Meta.select(B.codes(lens, 0), Nil{}), Nil{}) : Output()}:
  Native.EncoderReady{+c, +valid, plan} = accepted
  assembled(msb, lens, es, limit, cap, fuel_cap, ptr, fuel, encoded,
    Span.representable(B.codes(lens, 0), es, c, limit, fuel_cap, fuel, valid, encoded), fits, accepted)

def prove(+msb: Bool, +lens: List<&2, U32>, +es: List<&2, B.Encoding>, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    word: {L.pow2(32n) == limit : Nat}, ptr: {L.pow2(U32.to_nat(27)) == cap : Nat}, fuel: {L.pow2(16n) == fuel_cap : Nat},
    heap: N.lt(List.length(&2, B.Code, B.codes(lens, 0)), limit),
    +encoded: {B.Huff.encode_lens(lens) == Some{es} : Maybe<&2, List<&2, B.Encoding>>}, fits: Input.FitsCodes(Meta.select(B.codes(lens, 0), Nil{}))) ->
    {Laws.enc.roundtrip(msb, lens) == Input.symbols(Meta.select(B.codes(lens, 0), Nil{}), Nil{}) : Output()}:
  bounded(msb, lens, es, limit, cap, fuel_cap, ptr, fuel, encoded, fits, Native.accept(B.codes(lens, 0), es, limit, word, heap, encoded))
