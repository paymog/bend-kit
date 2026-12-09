import Base
import ./hpack.bend as Hp
import ./hpack-field-pair.bend as Pair
import ./hpack-integer-piece.bend as Piece
import ./hpack-field-reader.bend as Read
import ./hpack-cursor-span.bend as Span
import ./hpack-tag-window.bend as Window
import ./hpack-concat-layout.bend as Layout
import ./hpack-table-length.bend as Length
import ./hpack-concat-model.bend as Model
import ./hpack-piece-measure.bend as Measure
import ./hpack-block-position.bend as Pos
import ./hpack-traverse-proof.bend as Traverse
import ./hpack-block-proof.bend as Block
import ./hpack-budgets.bend as Budget
import ./hpack-wire-size.bend as Size
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Emit(+xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +en: Hp.State, +pieces: Layout.Pieces()) -> Type:
  @-acc: List<&1, Bytes.Bytes> ->
    {Hp.encode.go(xs, huff, enc, acc) == Some{(en, List.reverse.go(&1, Bytes.Bytes, Layout.buffers(pieces), acc))} : Maybe<&1, Hp.State & List<&1, Bytes.Bytes>>}

def Follow(+xs: List<&2, Hp.Field>, +s: String, +dec: Hp.State, +dn: Hp.State) -> Type:
  @+n: U32 -> @+t: Tree.Tree<U32> -> @+i: U32 -> @+before: String -> @+limit: Nat -> @+seen: Bool ->
    @+canonical: Wire.Canon(n, t) -> @+bound: Wire.Bounded(n, limit) -> @+width: MNat.le(limit, Lemmas.pow2(32n)) ->
    @+total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat} -> Window.prior(n, t, i, before, s) ->
    Traverse.Reads(xs, dec, Span.at(t, n, i), U32.is_eq(i, n), seen, dn)

def Details(+xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +en: Hp.State, +dn: Hp.State,
    +pieces: Layout.Pieces(), +s: String) -> Type:
  Pair.Same(en, dn) & (({Model.text(pieces) == s : String} & ByteLaws.all_canonical(Buffer.rl(pieces))) &
    ((MNat.le(List.length(&2, Hp.Field, xs), String.length(s)) & MNat.le(String.length(s), Size.fields(huff, xs))) &
      (Emit(xs, huff, enc, en, pieces) & Follow(xs, s, dec, dn))))

def Plan(+xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State) -> Type:
  &en: Hp.State -> &dn: Hp.State -> &pieces: Layout.Pieces() -> &s: String -> Details(xs, huff, enc, dec, en, dn, pieces, s)

def end.at(+dec: Hp.State, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +seen: Bool,
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}, prior: Window.prior(n, t, i, before, SNil{})) ->
    Traverse.Reads(Nil{}, dec, Span.at(t, n, i), U32.is_eq(i, n), seen, dec):
  (at, (span, rest)) = prior
  (Pos.end(i, n, t, before, total, at, span), {==})

def nil(+huff: Bool, +enc: Hp.State, +dec: Hp.State, same: Pair.Same(enc, dec)) -> Plan(Nil{}, huff, enc, dec):
  (enc, (dec, (Nil{}, (SNil{}, (same, (({==}, Unit{}), (({==}, {==}),
    (acc => {==}, +n => +t => +i => +before => +lim => +seen => +canonical => +bound => +width => +total => prior => end.at(dec, n, t, i, before, seen, total, prior)))))))))

def emit.cons(+f: Hp.Field, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +en: Hp.State, +final: Hp.State,
    +k: U32, +v: Tree.Tree<U32>, +pieces: Layout.Pieces(),
    head: {Hp.encode.field(f, huff, enc) == Some{(en, Head.buf(k, v))} : Maybe<&1, Hp.State & Bytes.Bytes>},
    rest: Emit(xs, huff, en, final, pieces)) -> Emit(Con{f, xs}, huff, enc, final, Con{(k, v), pieces}):
  acc => (
    %Equal.sym(Maybe<&1, Hp.State & List<&1, Bytes.Bytes>>, Hp.encode.go(Con{f, xs}, huff, enc, acc), Hp.encode.go(xs, huff, en, Con{Head.buf(k, v), acc}),
      Block.encode.cons(f, xs, huff, enc, acc, en, Head.buf(k, v), head)) :
      {_ == Some{(final, List.reverse.go(&1, Bytes.Bytes, Layout.buffers(pieces), Con{Head.buf(k, v), acc}))} : Maybe<&1, Hp.State & List<&1, Bytes.Bytes>>}
    rest(Con{Head.buf(k, v), acc}))

def follow.got(+f: Hp.Field, +xs: List<&2, Hp.Field>, +s: String, +r: String, +dec: Hp.State, +dn: Hp.State, +final: Hp.State,
    +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +limit: Nat, +seen: Bool,
    canonical: Wire.Canon(n, t), bound: Wire.Bounded(n, limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}, before_end: {U32.is_eq(i, n) == False{} : Bool},
    tail: Follow(xs, r, dn, final), got: Read.ReadResult(s, before, r, n, t, i, dec, dn, Some{f}, seen)) ->
    Traverse.Reads(Con{f, xs}, dec, Span.at(t, n, i), U32.is_eq(i, n), seen, final):
  (step, prior) = got
  +j = Window.next(s, i)
  (before_end, (dn, (Head.buf(n, t), (j, (n, (step, tail(n, t, j, before ++ s, limit, True{}, canonical, bound, width, total, prior)))))))

def follow.at(+f: Hp.Field, +xs: List<&2, Hp.Field>, +s: String, +r: String, +dec: Hp.State, +dn: Hp.State, +final: Hp.State,
    +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +limit: Nat, +seen: Bool,
    +canonical: Wire.Canon(n, t), +bound: Wire.Bounded(n, limit), +width: MNat.le(limit, Lemmas.pow2(32n)),
    +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    more: MNat.lt(0n, String.length(s)), head: Read.Reader(s, dec, dn, Some{f}, seen), tail: Follow(xs, r, dn, final),
    +at: {U32.to_nat(i) == String.length(before) : Nat}, +span: {Wire.text(n, t) == before ++ (s ++ r) : String}, reads: Packed.Reads(s ++ r, t, i)) ->
    Traverse.Reads(Con{f, xs}, dec, Span.at(t, n, i), U32.is_eq(i, n), seen, final):
  follow.got(f, xs, s, r, dec, dn, final, n, t, i, before, limit, seen, canonical, bound, width, total,
    Pos.nonend(i, n, t, before, s ++ r, total, at, span, Pos.positive.append(s, r, more)), tail,
    head(n, t, i, before, r, limit, canonical, bound, width, total, (at, (span, reads))))

def follow.prior(+f: Hp.Field, +xs: List<&2, Hp.Field>, +s: String, +r: String, +dec: Hp.State, +dn: Hp.State, +final: Hp.State,
    +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +limit: Nat, +seen: Bool,
    canonical: Wire.Canon(n, t), bound: Wire.Bounded(n, limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    more: MNat.lt(0n, String.length(s)), head: Read.Reader(s, dec, dn, Some{f}, seen), tail: Follow(xs, r, dn, final), input: Window.prior(n, t, i, before, s ++ r)) ->
    Traverse.Reads(Con{f, xs}, dec, Span.at(t, n, i), U32.is_eq(i, n), seen, final):
  (+at, (+span, reads)) = input
  follow.at(f, xs, s, r, dec, dn, final, n, t, i, before, limit, seen, canonical, bound, width, total, more, head, tail, at, span, reads)

def follow.cons(+f: Hp.Field, +xs: List<&2, Hp.Field>, +s: String, +r: String, +dec: Hp.State, +dn: Hp.State, +final: Hp.State,
    more: MNat.lt(0n, String.length(s)), head: @seen: Bool -> Read.Reader(s, dec, dn, Some{f}, seen), tail: Follow(xs, r, dn, final)) ->
    Follow(Con{f, xs}, s ++ r, dec, final):
  +n => +t => +i => +before => +lim => +seen => +canon => +bound => +width => +total => prior =>
    follow.prior(f, xs, s, r, dec, dn, final, n, t, i, before, lim, seen, canon, bound, width, total, more, head(seen), tail, prior)

def cons.parts(+f: Hp.Field, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +en: Hp.State, +dn: Hp.State,
    +n: U32, +t: Tree.Tree<U32>, +s: String,
    encoded: {Hp.encode.field(f, huff, enc) == Some{(en, Head.buf(n, t))} : Maybe<&1, Hp.State & Bytes.Bytes>},
    canon: Wire.Canon(n, t), observed: {Wire.text(n, t) == s : String}, +positive: MNat.lt(0n, String.length(s)),
    upper: MNat.le(String.length(s), Size.line(huff, f)), reader: @seen: Bool -> Read.Reader(s, dec, dn, Some{f}, seen),
    tail: Plan(xs, huff, en, dn)) -> Plan(Con{f, xs}, huff, enc, dec):
  (+ef, (+df, (+ps, (+r, (same, ((spelling, canons), ((min, max), (emit, follow)))))))) = tail
  (ef, (df, (Con{(n, t), ps}, (s ++ r, (same,
    ((Measure.text.cons(n, t, ps, s, r, observed, spelling), (canon, canons)),
      ((Budget.length(s, r, 1n, Length.count(xs), MNat.succ_le_of_lt(0n, String.length(s), positive), min),
        Budget.join(s, r, Size.line(huff, f), Size.fields(huff, xs), upper, max)),
        (emit.cons(f, xs, huff, enc, en, ef, n, t, ps, encoded, emit), follow.cons(f, xs, s, r, dec, dn, df, positive, reader, follow)))))))))

def cons.wire(+f: Hp.Field, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +en: Hp.State, +dn: Hp.State,
    +s: String, -b: Bytes.Bytes,
    encoded: {Hp.encode.field(f, huff, enc) == Some{(en, b)} : Maybe<&1, Hp.State & Bytes.Bytes>},
    positive: MNat.lt(0n, String.length(s)), upper: MNat.le(String.length(s), Size.line(huff, f)),
    reader: @seen: Bool -> Read.Reader(s, dec, dn, Some{f}, seen), piece: Piece.Piece(b, s), tail: Plan(xs, huff, en, dn)) ->
    Plan(Con{f, xs}, huff, enc, dec):
  (+n, (+t, (built, (canon, observed)))) = piece
  cons.parts(f, xs, huff, enc, dec, en, dn, n, t, s,
    (%built : {Hp.encode.field(f, huff, enc) == Some{(en, _)} : Maybe<&1, Hp.State & Bytes.Bytes>}; encoded), canon, observed, positive, upper, reader, tail)

def cons(+f: Hp.Field, +xs: List<&2, Hp.Field>, +huff: Bool, +enc: Hp.State, +dec: Hp.State,
    step: Pair.FieldPair(f, huff, enc, dec), tail: @+en: Hp.State -> @+dn: Hp.State -> Pair.Later(enc, en, dn) -> Plan(xs, huff, en, dn)) ->
    Plan(Con{f, xs}, huff, enc, dec):
  (+en, (+dn, (+s, (b, (encoded, (piece, (later, (positive, (upper, read))))))))) = step
  cons.wire(f, xs, huff, enc, dec, en, dn, s, b, encoded, positive, upper, read, piece, tail(en, dn, later))
