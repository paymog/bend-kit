import Base
import ./hpack.bend as Hp
import ./hpack-preamble-proof.bend as Preamble
import ./hpack-preamble-state.bend as State
import ./hpack-preamble-encode.bend as PreEncode
import ./hpack-preamble-decode.bend as PreDecode
import ./hpack-block-encode.bend as Encode
import ./hpack-block-decode.bend as Decode
import ./hpack-field-plan.bend as Plan
import ./hpack-field-pair.bend as Pair
import ./hpack-plan-build.bend as Build
import ./hpack-dynamic-index.bend as Index
import ./hpack-concat-layout.bend as Layout
import ./hpack-concat-model.bend as Model
import ./hpack-piece-measure.bend as Measure
import ./hpack-packed-literal.bend as Pack
import ./hpack-integer-piece.bend as Piece
import ./hpack-concat-reads.bend as Reads
import ./hpack-tag-window.bend as Window
import ./hpack-state-sync.bend as Sync
import ./hpack-table-length.bend as Length
import ./hpack-budgets.bend as Budget
import ./hpack-wire-size.bend as Size
import ./frame-header-proof.bend as Head
import ./frame-bytes-proof.bend as Wire
import ../bytes/append-proof.bend as Packed
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/buffer-proof.bend as Buffer
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Allowed(+sizes: List<&2, U32>, +st: Hp.State) -> Type:
  Preamble.Allows(sizes, Sync.allowed(st), Sync.minimum(st), Maybe.is_none(&2, U32, Sync.pending(st)))

def Roundtrip(+xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State) -> Type:
  &en: Hp.State -> &dn: Hp.State -> &b: Bytes.Bytes ->
    {Hp.encode(xs, huff, enc) == Some{(en, b)} : Maybe<&1, Hp.State & Bytes.Bytes>} &
    ({Hp.decode(b, dec) == Some{(dn, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>} & Pair.Same(en, dn))

def decode.fuel(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +dec: Hp.State, +dn: Hp.State, +n: U32, +t: Tree.Tree<U32>, +s: String, +lim: Nat,
    +canon: Wire.Canon(n, t), +bound: Wire.Bounded(n, lim), +width: MNat.le(lim, Lemmas.pow2(32n)), +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    follow: Plan.Follow(xs, s, PreDecode.final(sizes, dec), dn), allowed: Allowed(sizes, dec), prior: Window.prior(n, t, 0, SNil{}, PreDecode.spell(sizes) ++ s),
    fuel: &extra: Nat -> {Nat.add(PreDecode.count(sizes), Nat.add(Length.count(xs), extra)) == 1n+U32.to_nat(n) : Nat}) ->
    {Hp.decode(Head.buf(n, t), dec) == Some{(dn, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  (+extra, exact) = fuel
  Decode.end(sizes, xs, dec, dn, n, t, s, lim, extra, canon, bound, width, total, exact, follow,
    Decode.prefix(sizes, dec, n, t, s, lim, Nat.add(Length.count(xs), extra), canon, bound, width, total, prior, allowed))

def decode.packed(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +dec: Hp.State, +dn: Hp.State, +n: U32, +t: Tree.Tree<U32>, +s: String, +lim: Nat,
    +canon: Wire.Canon(n, t), +bound: Wire.Bounded(n, lim), +width: MNat.le(lim, Lemmas.pow2(32n)), +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    +spelled: {Wire.text(n, t) == PreDecode.spell(sizes) ++ s : String}, +measure: {String.length(PreDecode.spell(sizes) ++ s) == U32.to_nat(n) : Nat},
    enough: MNat.le(Nat.add(PreDecode.count(sizes), Length.count(xs)), String.length(PreDecode.spell(sizes) ++ s)),
    follow: Plan.Follow(xs, s, PreDecode.final(sizes, dec), dn), allowed: Allowed(sizes, dec)) ->
    {Hp.decode(Head.buf(n, t), dec) == Some{(dn, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  +a = PreDecode.count(sizes)
  +b = Length.count(xs)
  +all = PreDecode.spell(sizes) ++ s
  decode.fuel(sizes, xs, dec, dn, n, t, s, lim, canon, bound, width, total, follow, allowed,
    ({==}, (spelled, Reads.reads(all, t, n, lim, Equal.sym(Nat, String.length(all), U32.to_nat(n), measure),
      MNat.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), lim, MNat.le_add_right(U32.to_nat(n), 3n), bound), width, spelled))),
    Decode.fuel(a, b, U32.to_nat(n), (%measure : MNat.le(Nat.add(a, b), _); enough)))

def finish(+xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +en: Hp.State, +dn: Hp.State, b: Bytes.Bytes,
    encoded: {Hp.encode(xs, huff, enc) == Some{(en, b)} : Maybe<&1, Hp.State & Bytes.Bytes>},
    decoded: {Hp.decode(b, dec) == Some{(dn, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}, same: Pair.Same(en, dn)) -> Roundtrip(xs, huff, enc, dec):
  (en, (dn, (b, (encoded, (decoded, same)))))

def packet.tree(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +en: Hp.State, +dn: Hp.State,
    +pre: Layout.Pieces(), +fields: Layout.Pieces(), +s: String, +lim: Nat, +width: MNat.le(lim, Lemmas.pow2(32n)),
    same: Pair.Same(en, dn), prepared: {Hp.encode.prepare(enc) == (State.enc(sizes, enc), Layout.buffers(pre)) : Hp.State & List<&1, Bytes.Bytes>},
    emit: Plan.Emit(xs, huff, State.enc(sizes, enc), en, fields), follow: Plan.Follow(xs, s, PreDecode.final(sizes, dec), dn), allowed: Allowed(sizes, dec),
    enough: MNat.le(Nat.add(PreDecode.count(sizes), Length.count(xs)), String.length(PreDecode.spell(sizes) ++ s)),
    room: MNat.lt(Nat.add(String.length(PreDecode.spell(sizes) ++ s), 3n), lim),
    +n: U32, +t: Tree.Tree<U32>, packed: {Bytes.concat(Layout.buffers(Encode.join(pre, fields))) == Head.buf(n, t) : Bytes.Bytes},
    +canon: Wire.Canon(n, t), +text: {Wire.text(n, t) == PreDecode.spell(sizes) ++ s : String}) -> Roundtrip(xs, huff, enc, dec):
  +all = PreDecode.spell(sizes) ++ s
  +total = Measure.length.piece(n, t)
  +measure : {String.length(all) == U32.to_nat(n) : Nat} = (%text : {String.length(_) == U32.to_nat(n) : Nat}; total)
  +bound : Wire.Bounded(n, lim) = (%measure : MNat.lt(Nat.add(_, 3n), lim); room)
  encoded : {Hp.encode(xs, huff, enc) == Some{(en, Head.buf(n, t))} : Maybe<&1, Hp.State & Bytes.Bytes>} =
    Encode.encoded(xs, huff, enc, State.enc(sizes, enc), en, pre, fields, Head.buf(n, t), prepared, emit, Encode.order(pre, fields), packed)
  decoded : {Hp.decode(Head.buf(n, t), dec) == Some{(dn, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>} =
    decode.packed(sizes, xs, dec, dn, n, t, s, lim, canon, bound, width, total, text, measure, enough, follow, allowed)
  finish(xs, huff, enc, dec, en, dn, Head.buf(n, t), encoded, decoded, same)

def packet(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +en: Hp.State, +dn: Hp.State,
    +pre: Layout.Pieces(), +fields: Layout.Pieces(), +s: String, +lim: Nat, +width: MNat.le(lim, Lemmas.pow2(32n)),
    same: Pair.Same(en, dn), prepared: {Hp.encode.prepare(enc) == (State.enc(sizes, enc), Layout.buffers(pre)) : Hp.State & List<&1, Bytes.Bytes>},
    emit: Plan.Emit(xs, huff, State.enc(sizes, enc), en, fields), follow: Plan.Follow(xs, s, PreDecode.final(sizes, dec), dn), allowed: Allowed(sizes, dec),
    enough: MNat.le(Nat.add(PreDecode.count(sizes), Length.count(xs)), String.length(PreDecode.spell(sizes) ++ s)),
    room: MNat.lt(Nat.add(String.length(PreDecode.spell(sizes) ++ s), 3n), lim),
    piece: Piece.Piece(Bytes.concat(Layout.buffers(Encode.join(pre, fields))), PreDecode.spell(sizes) ++ s)) -> Roundtrip(xs, huff, enc, dec):
  (+n, (+t, (packed, (canon, text)))) = piece
  packet.tree(sizes, xs, huff, enc, dec, en, dn, pre, fields, s, lim, width, same, prepared, emit, follow, allowed, enough, room, n, t, packed, canon, text)

def packed(+parts: Layout.Pieces(), +text: String, +lim: Nat, width: MNat.le(lim, Lemmas.pow2(32n)), valid: ByteLaws.all_canonical(Buffer.rl(parts)),
    +spelling: {Model.text(parts) == text : String}, measured: {String.length(Model.text(parts)) == ByteLaws.total(Buffer.rl(parts)) : Nat},
    room: MNat.lt(Nat.add(String.length(text), 3n), lim)) -> Piece.Piece(Bytes.concat(Layout.buffers(parts)), text):
  bound : MNat.lt(Nat.add(ByteLaws.total(Buffer.rl(parts)), 3n), lim) =
    (%measured : MNat.lt(Nat.add(_, 3n), lim)
     %Equal.sym(String, Model.text(parts), text, spelling) : MNat.lt(Nat.add(String.length(_), 3n), lim)
     room)
  %spelling : Piece.Piece(Bytes.concat(Layout.buffers(parts)), _)
  Pack.concat(parts, lim, valid, bound, width)

def spelling(+pre: Layout.Pieces(), +fields: Layout.Pieces(), +a: String, +b: String,
    lead: {Model.text(pre) == a : String}, body: {Model.text(fields) == b : String}) ->
    {Model.text(Encode.join(pre, fields)) == a ++ b : String}:
  %Equal.sym(String, Model.text(Encode.join(pre, fields)), Model.text(pre) ++ Model.text(fields), Encode.text(pre, fields)) : {_ == a ++ b : String}
  %lead : {Model.text(pre) ++ Model.text(fields) == _ ++ b : String}
  %body : {Model.text(pre) ++ Model.text(fields) == Model.text(pre) ++ _ : String}
  {==}

def layout(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +en: Hp.State, +dn: Hp.State,
    +pre: Layout.Pieces(), +fields: Layout.Pieces(), +s: String, +lim: Nat, +width: MNat.le(lim, Lemmas.pow2(32n)),
    same: Pair.Same(en, dn), prepared: {Hp.encode.prepare(enc) == (State.enc(sizes, enc), Layout.buffers(pre)) : Hp.State & List<&1, Bytes.Bytes>},
    emit: Plan.Emit(xs, huff, State.enc(sizes, enc), en, fields), follow: Plan.Follow(xs, s, PreDecode.final(sizes, dec), dn), allowed: Allowed(sizes, dec),
    canonical: ByteLaws.all_canonical(Buffer.rl(Encode.join(pre, fields))),
    words: {Model.text(Encode.join(pre, fields)) == PreDecode.spell(sizes) ++ s : String},
    enough: MNat.le(Nat.add(PreDecode.count(sizes), Length.count(xs)), String.length(PreDecode.spell(sizes) ++ s)),
    +room: MNat.lt(Nat.add(String.length(PreDecode.spell(sizes) ++ s), 3n), lim)) -> Roundtrip(xs, huff, enc, dec):
  +both = Encode.join(pre, fields)
  packet(sizes, xs, huff, enc, dec, en, dn, pre, fields, s, lim, width, same, prepared, emit, follow, allowed, enough, room,
    packed(both, PreDecode.spell(sizes) ++ s, lim, width, canonical, words, Measure.length(both), room))

def prepared(+sizes: List<&2, U32>, +st: Hp.State, +pre: Layout.Pieces(),
    scheduled: {Hp.encode.prepare(st) == Preamble.result(sizes, st) : Hp.State & List<&1, Bytes.Bytes>},
    written: {Preamble.pieces(sizes) == Layout.buffers(pre) : List<&1, Bytes.Bytes>}) ->
    {Hp.encode.prepare(st) == (State.enc(sizes, st), Layout.buffers(pre)) : Hp.State & List<&1, Bytes.Bytes>}:
  %Equal.sym(Hp.State & List<&1, Bytes.Bytes>, Hp.encode.prepare(st), Preamble.result(sizes, st), scheduled) :
    {_ == (State.enc(sizes, st), Layout.buffers(pre)) : Hp.State & List<&1, Bytes.Bytes>}
  %written : {Preamble.result(sizes, st) == (State.enc(sizes, st), _) : Hp.State & List<&1, Bytes.Bytes>}
  State.result(sizes, st)

def word.bounds(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +huff: Bool, +s: String, +lim: Nat,
    a: MNat.le(PreDecode.count(sizes), String.length(PreDecode.spell(sizes))), b: MNat.le(Length.count(xs), String.length(s)),
    c: MNat.le(String.length(PreDecode.spell(sizes)), PreEncode.max(sizes)), d: MNat.le(String.length(s), Size.fields(huff, xs)),
    fit: MNat.lt(Nat.add(Nat.add(PreEncode.max(sizes), Size.fields(huff, xs)), 3n), lim)) ->
    MNat.le(Nat.add(PreDecode.count(sizes), Length.count(xs)), String.length(PreDecode.spell(sizes) ++ s)) &
      MNat.lt(Nat.add(String.length(PreDecode.spell(sizes) ++ s), 3n), lim):
  +a_text = PreDecode.spell(sizes)
  +max_pre = PreEncode.max(sizes)
  +max_fields = Size.fields(huff, xs)
  (Budget.length(a_text, s, PreDecode.count(sizes), Length.count(xs), a, b),
    Size.room(String.length(a_text ++ s), Nat.add(max_pre, max_fields), lim, Budget.join(a_text, s, max_pre, max_fields, c, d), fit))

def ordered(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +en: Hp.State, +dn: Hp.State,
    +pre: Layout.Pieces(), +fields: Layout.Pieces(), +s: String, +lim: Nat, +width: MNat.le(lim, Lemmas.pow2(32n)),
    same: Pair.Same(en, dn), prep: {Hp.encode.prepare(enc) == (State.enc(sizes, enc), Layout.buffers(pre)) : Hp.State & List<&1, Bytes.Bytes>},
    emit: Plan.Emit(xs, huff, State.enc(sizes, enc), en, fields), follow: Plan.Follow(xs, s, PreDecode.final(sizes, dec), dn), allowed: Allowed(sizes, dec),
    c_pre: ByteLaws.all_canonical(Buffer.rl(pre)), c_fields: ByteLaws.all_canonical(Buffer.rl(fields)),
    text_pre: {Model.text(pre) == PreDecode.spell(sizes) : String}, text_fields: {Model.text(fields) == s : String},
    bounds: MNat.le(Nat.add(PreDecode.count(sizes), Length.count(xs)), String.length(PreDecode.spell(sizes) ++ s)) &
      MNat.lt(Nat.add(String.length(PreDecode.spell(sizes) ++ s), 3n), lim)) -> Roundtrip(xs, huff, enc, dec):
  (enough, room) = bounds
  layout(sizes, xs, huff, enc, dec, en, dn, pre, fields, s, lim, width, same, prep, emit, follow, allowed,
    Encode.canon(pre, fields, c_pre, c_fields), spelling(pre, fields, PreDecode.spell(sizes), s, text_pre, text_fields), enough, room)

def round(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat,
    +width: MNat.le(lim, Lemmas.pow2(32n)), allowed: Allowed(sizes, dec),
    fit: MNat.lt(Nat.add(Nat.add(PreEncode.max(sizes), Size.fields(huff, xs)), 3n), lim),
    scheduled: {Hp.encode.prepare(enc) == Preamble.result(sizes, enc) : Hp.State & List<&1, Bytes.Bytes>},
    updates: PreEncode.Updates(sizes), plan: Plan.Plan(xs, huff, State.enc(sizes, enc), PreDecode.final(sizes, dec))) ->
    Roundtrip(xs, huff, enc, dec):
  (+pre, (written, ((text_pre, c_pre), (min_pre, max_pre)))) = updates
  (+en, (+dn, (+fields, (+s, (same, ((text_fields, c_fields), ((min_fields, max_fields), (emit, follow)))))))) = plan
  ordered(sizes, xs, huff, enc, dec, en, dn, pre, fields, s, lim, width, same, prepared(sizes, enc, pre, scheduled, written), emit, follow, allowed,
    c_pre, c_fields, text_pre, text_fields, word.bounds(sizes, xs, huff, s, lim, min_pre, min_fields, max_pre, max_fields, fit))

def schedule(enc: Hp.State) -> List<&2, U32>:
  Hp.State{xs, used, cap, peer, pending, minimum} = enc
  Preamble.sizes(pending, minimum)

def scheduled(+enc: Hp.State) ->
    {Hp.encode.prepare(enc) == Preamble.result(schedule(enc), enc) : Hp.State & List<&1, Bytes.Bytes>}:
  Hp.State{xs, used, cap, peer, pending, minimum} = enc
  Preamble.prepared(xs, used, cap, peer, pending, minimum)

def ready.keep(+dec: Hp.State, +ok: {Maybe.is_none(&2, U32, Sync.pending(dec)) == True{} : Bool}) ->
    Allowed(Nil{}, dec) & {Hp.decode.ready(dec) == True{} : Bool}:
  (ok, State.ready.after(Nil{}, dec, ok))

def keep(+sizes: List<&2, U32>, +dec: Hp.State, ok: Allowed(sizes, dec)) ->
    Allowed(sizes, dec) & {Hp.decode.ready(PreDecode.final(sizes, dec)) == True{} : Bool}:
  match sizes:
    case Nil{}: ready.keep(dec, ok)
    case Con{+n, +tail}:
      (ok, (%Equal.sym(Hp.State, PreDecode.final(Con{n, tail}, dec), PreDecode.final(tail, State.updated(n, dec)), State.final.step(n, tail, dec)) :
        {Hp.decode.ready(_) == True{} : Bool}; State.final.ready(tail, State.updated(n, dec), State.updated.ready(n, dec))))

def build(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    +width: MNat.le(lim, Lemmas.pow2(32n)), same: Pair.Same(enc, dec), budget: Budget.TableFits(Length.count(xs), enc, lim),
    modes: Index.Modes(Index.entries(enc)), cap_eq: {cap == 4294967295 : U32}, valid: Build.Valid(huff, xs, lim, cap),
    fit: MNat.lt(Nat.add(Size.fields(huff, xs), 3n), lim), ready: {Hp.decode.ready(PreDecode.final(sizes, dec)) == True{} : Bool}) ->
    Plan.Plan(xs, huff, State.enc(sizes, enc), PreDecode.final(sizes, dec)):
  Build.build(xs, huff, State.enc(sizes, enc), PreDecode.final(sizes, dec), lim, cap, State.same(sizes, enc, dec, same), ready, width, fit,
    State.budget(sizes, enc, Length.count(xs), lim, budget), cap_eq, valid, State.modes(sizes, enc, modes))

def checked(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    +width: MNat.le(lim, Lemmas.pow2(32n)), same: Pair.Same(enc, dec), budget: Budget.TableFits(Length.count(xs), enc, lim),
    modes: Index.Modes(Index.entries(enc)), cap_eq: {cap == 4294967295 : U32}, valid: Build.Valid(huff, xs, lim, cap),
    fit: MNat.lt(Nat.add(Nat.add(PreEncode.max(sizes), Size.fields(huff, xs)), 3n), lim),
    sched: {Hp.encode.prepare(enc) == Preamble.result(sizes, enc) : Hp.State & List<&1, Bytes.Bytes>},
    parts: MNat.lt(Nat.add(PreEncode.max(sizes), 3n), lim) & MNat.lt(Nat.add(Size.fields(huff, xs), 3n), lim),
    recv: Allowed(sizes, dec) & {Hp.decode.ready(PreDecode.final(sizes, dec)) == True{} : Bool}) ->
    Roundtrip(xs, huff, enc, dec):
  (pre, fields) = parts
  (allowed, ready) = recv
  round(sizes, xs, huff, enc, dec, lim, width, allowed, fit, sched, PreEncode.emit(sizes, lim, width, pre),
    build(sizes, xs, huff, enc, dec, lim, cap, width, same, budget, modes, cap_eq, valid, fields, ready))

def Fit(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +huff: Bool, +lim: Nat) -> Data:
  MNat.lt(Nat.add(Nat.add(PreEncode.max(sizes), Size.fields(huff, xs)), 3n), lim)

def prove(+xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    width: MNat.le(lim, Lemmas.pow2(32n)), same: Pair.Same(enc, dec), budget: Budget.TableFits(Length.count(xs), enc, lim),
    modes: Index.Modes(Index.entries(enc)), cap_eq: {cap == 4294967295 : U32}, valid: Build.Valid(huff, xs, lim, cap),
    +fit: Fit(schedule(enc), xs, huff, lim), allowed: Allowed(schedule(enc), dec)) -> Roundtrip(xs, huff, enc, dec):
  +sizes = schedule(enc)
  checked(sizes, xs, huff, enc, dec, lim, cap, width, same, budget, modes, cap_eq, valid, fit, scheduled(enc),
    Budget.add(PreEncode.max(sizes), Size.fields(huff, xs), lim, fit), keep(sizes, dec, allowed))
