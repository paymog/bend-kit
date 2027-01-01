import Base
import ./hpack.bend as Hp
import ./hpack-cursor-span.bend as Span
import ./hpack-tag-window.bend as Window
import ./hpack-literal-window.bend as Literal
import ./hpack-wire-consume.bend as Consume
import ./hpack-field-decode.bend as Decode
import ./hpack-field-reader.bend as Read
import ./hpack-step-round.bend as Step
import ./hpack-representation-wire.bend as Tag
import ./hpack-integer-span.bend as Int
import ./hpack-piece-measure.bend as Measure
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def unfuse(+n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +a: String, +b: String, +after: String,
    p: Window.prior(n, t, i, before, (a ++ b) ++ after)) -> Window.prior(n, t, i, before, a ++ (b ++ after)):
  %Packed.append_assoc(a, b, after) : Window.prior(n, t, i, before, _)
  p

def fuse(+n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +a: String, +b: String, +after: String,
    p: Window.prior(n, t, Window.next(b, Window.next(a, i)), (before ++ a) ++ b, after)) ->
    Window.prior(n, t, Window.next(a ++ b, i), before ++ (a ++ b), after):
  %Equal.sym(U32, Window.next(a ++ b, i), Window.next(b, Window.next(a, i)), Literal.advance(a, b, i)) :
    Window.prior(n, t, _, before ++ (a ++ b), after)
  %Packed.append_assoc(before, a, b) : Window.prior(n, t, Window.next(b, Window.next(a, i)), _, after)
  p

def Payload(+huff: Bool, +count: U32, +tree: Tree.Tree<U32>, +text: String) -> Type:
  Wire.Canon(count, tree) & {Hp.literal.decoded(huff, Head.buf(count, tree)) == Some{text} : Maybe<&2, String>}

def LiteralResult(+s: String, +text: String, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String) -> Type:
  {Hp.literal(Span.at(t, n, i)) == Some{(Span.at(t, n, Window.next(s, i)), text)} : Maybe<&1, Hp.Cursor & String>} &
    Window.prior(n, t, Window.next(s, i), before ++ s, after)

def read(+huff: Bool, +count: U32, +tree: Tree.Tree<U32>, +text: String, +n: U32, +t: Tree.Tree<U32>, +i: U32,
    +before: String, +after: String, +limit: Nat, canon: Wire.Canon(n, t), bound: Wire.Bounded(n, limit),
    width: MNat.le(limit, Lemmas.pow2(32n)), total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    payload: Payload(huff, count, tree, text), prior: Window.prior(n, t, i, before, Literal.text(huff, count, tree) ++ after)) ->
    LiteralResult(Literal.text(huff, count, tree), text, n, t, i, before, after):
  (pc, decoded) = payload
  Consume.take.literal(huff, count, n, t, i, tree, text, limit, before, after, canon, pc, width, bound, total,
    Measure.length.piece(count, tree), decoded, prior)

def NameResult(+s: String, +index: U32, +st: Hp.State, +text: String, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String) -> Type:
  {Hp.name.read(index, st, Span.at(t, n, i)) == Some{(Span.at(t, n, Window.next(s, i)), text)} : Maybe<&1, Hp.Cursor & String>} &
    Window.prior(n, t, Window.next(s, i), before ++ s, after)

def NameReader(+s: String, +index: U32, +st: Hp.State, +text: String) -> Type:
  @+n: U32 -> @+t: Tree.Tree<U32> -> @+i: U32 -> @+before: String -> @+after: String -> @+limit: Nat ->
    Wire.Canon(n, t) -> Wire.Bounded(n, limit) -> MNat.le(limit, Lemmas.pow2(32n)) ->
    {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat} -> Window.prior(n, t, i, before, s ++ after) ->
    NameResult(s, index, st, text, n, t, i, before, after)

def name.hit(+index: U32, +st: Hp.State, +text: String,
    found: @c: Hp.Cursor -> {Hp.name.read(index, st, c) == Some{(c, text)} : Maybe<&1, Hp.Cursor & String>}) ->
    NameReader(SNil{}, index, st, text):
  +n => +t => +i => +before => after => limit => canon => bound => width => total => prior =>
    (found(Span.at(t, n, i)), (%Equal.sym(String, before ++ SNil{}, before, Packed.append_nil(before)) : Window.prior(n, t, i, _, after); prior))

def name.read(+s: String, +st: Hp.State, +text: String, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String,
    got: LiteralResult(s, text, n, t, i, before, after)) -> NameResult(s, 0, st, text, n, t, i, before, after):
  (read, rest) = got
  (Step.literal_name(st, Span.at(t, n, i), Span.at(t, n, Window.next(s, i)), text, read), rest)

def name.miss(+huff: Bool, +count: U32, +tree: Tree.Tree<U32>, +text: String, +st: Hp.State,
    payload: Payload(huff, count, tree, text)) -> NameReader(Literal.text(huff, count, tree), 0, st, text):
  +n => +t => +i => +before => +after => limit => canon => bound => width => total => prior =>
    name.read(Literal.text(huff, count, tree), st, text, n, t, i, before, after,
      read(huff, count, tree, text, n, t, i, before, after, limit, canon, bound, width, total, payload, prior))

def BodyResult(+a: String, +b: String, +index: U32, +st: Hp.State, +name: String, +value: String,
    +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String) -> Type:
  Decode.Text(index, st, name, value, Span.at(t, n, i), Span.at(t, n, Window.next(a ++ b, i))) &
    Window.prior(n, t, Window.next(a ++ b, i), before ++ (a ++ b), after)

def body.read(+a: String, +b: String, +index: U32, +st: Hp.State, +name: String, +value: String,
    +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String,
    got: Decode.Text(index, st, name, value, Span.at(t, n, i), Span.at(t, n, Window.next(b, Window.next(a, i)))),
    rest: Window.prior(n, t, Window.next(b, Window.next(a, i)), (before ++ a) ++ b, after)) ->
    BodyResult(a, b, index, st, name, value, n, t, i, before, after):
  ((%Equal.sym(U32, Window.next(a ++ b, i), Window.next(b, Window.next(a, i)), Literal.advance(a, b, i)) :
    Decode.Text(index, st, name, value, Span.at(t, n, i), Span.at(t, n, _)); got),
    fuse(n, t, i, before, a, b, after, rest))

def body.value(+a: String, +b: String, +index: U32, +st: Hp.State, +name: String, +value: String,
    +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String,
    read_name: {Hp.name.read(index, st, Span.at(t, n, i)) == Some{(Span.at(t, n, Window.next(a, i)), name)} : Maybe<&1, Hp.Cursor & String>},
    got: LiteralResult(b, value, n, t, Window.next(a, i), before ++ a, after)) ->
    BodyResult(a, b, index, st, name, value, n, t, i, before, after):
  (read_value, rest) = got
  body.read(a, b, index, st, name, value, n, t, i, before, after, (Span.at(t, n, Window.next(a, i)), (read_name, read_value)), rest)

def body.name(+a: String, +index: U32, +st: Hp.State, +name: String, +value: String,
    +huff: Bool, +count: U32, +tree: Tree.Tree<U32>, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String, +limit: Nat,
    canon: Wire.Canon(n, t), bound: Wire.Bounded(n, limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}, payload: Payload(huff, count, tree, value),
    got: NameResult(a, index, st, name, n, t, i, before, Literal.text(huff, count, tree) ++ after)) ->
    BodyResult(a, Literal.text(huff, count, tree), index, st, name, value, n, t, i, before, after):
  (read_name, rest) = got
  body.value(a, Literal.text(huff, count, tree), index, st, name, value, n, t, i, before, after, read_name,
    read(huff, count, tree, value, n, t, Window.next(a, i), before ++ a, after, limit, canon, bound, width, total, payload, rest))

type LiteralMode is Data:
  Insert{}
  Plain{}
  Never{}

def tag(mode: LiteralMode) -> Tag.Tag:
  match mode:
    case Insert{}: Tag.Insert{}
    case Plain{}: Tag.Plain{}
    case Never{}: Tag.Never{}

def field(+mode: LiteralMode, name: String, value: String) -> Hp.Field:
  Hp.Field{name, value, Tag.mode(tag(mode))}

def next(mode: LiteralMode, name: String, value: String, st: Hp.State) -> Hp.State:
  match mode:
    case Insert{}: Hp.table.insert(Hp.Field{name, value, 0}, st)
    case Plain{}: st
    case Never{}: st

def decode(mode: LiteralMode, +index: U32, +st: Hp.State, +n: String, +v: String, -start: Hp.Cursor, -body: Hp.Cursor, -end: Hp.Cursor, +seen: Bool,
    ready: {Hp.decode.ready(st) == True{} : Bool},
    wire: Int.Decodes(Tag.byte(tag(mode), index), Tag.mask(tag(mode)), index, start, body), text: Decode.Text(index, st, n, v, body, end)) ->
    {Hp.decode.one(start, st, seen) == Some{Hp.Step{next(mode, n, v, st), end, Some{field(mode, n, v)}}} : Maybe<&1, Hp.Step>}:
  match mode:
    case Insert{}:
      Decode.insert(index, st, n, v, start, body, end, seen, ready, Tag.dispatch(Tag.Insert{}, index, Tag.low(Tag.Insert{}, index)), wire, text)
    case Plain{}:
      Decode.unindexed(Tag.Plain{}, index, st, n, v, start, body, end, seen, ready, Tag.dispatch(Tag.Plain{}, index, Tag.low(Tag.Plain{}, index)), {==}, {==},
        Tag.mode.plain(index, Tag.low(Tag.Plain{}, index)), wire, text)
    case Never{}:
      Decode.unindexed(Tag.Never{}, index, st, n, v, start, body, end, seen, ready, Tag.dispatch(Tag.Never{}, index, Tag.low(Tag.Never{}, index)), {==}, {==},
        Tag.mode.never(index, Tag.low(Tag.Never{}, index)), wire, text)

def field.body(+mode: LiteralMode, +index: U32, +st: Hp.State, +name: String, +value: String, +seen: Bool,
    +a: String, +b: String, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String,
    ready: {Hp.decode.ready(st) == True{} : Bool},
    wire: Int.Decodes(Tag.byte(tag(mode), index), Tag.mask(tag(mode)), index, Span.at(t, n, i), Span.at(t, n, Window.next(Tag.text(tag(mode), index), i))),
    body: BodyResult(a, b, index, st, name, value, n, t, Window.next(Tag.text(tag(mode), index), i), before ++ Tag.text(tag(mode), index), after)) ->
    Read.ReadResult(Tag.text(tag(mode), index) ++ (a ++ b), before, after, n, t, i, st, next(mode, name, value, st), Some{field(mode, name, value)}, seen):
  (text, rest) = body
  +s = Tag.text(tag(mode), index)
  ((%Equal.sym(U32, Window.next(s ++ (a ++ b), i), Window.next(a ++ b, Window.next(s, i)), Literal.advance(s, a ++ b, i)) :
    {Hp.decode.one(Span.at(t, n, i), st, seen) ==
      Some{Hp.Step{next(mode, name, value, st), Span.at(t, n, _), Some{field(mode, name, value)}}} : Maybe<&1, Hp.Step>}
    decode(mode, index, st, name, value, Span.at(t, n, i), Span.at(t, n, Window.next(s, i)), Span.at(t, n, Window.next(a ++ b, Window.next(s, i))), seen, ready, wire, text)),
    fuse(n, t, i, before, s, a ++ b, after, rest))

def field.prefix(+mode: LiteralMode, +index: U32, +st: Hp.State, +name: String, +value: String, +seen: Bool,
    +a: String, +huff: Bool, +count: U32, +tree: Tree.Tree<U32>, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String, +limit: Nat,
    +canon: Wire.Canon(n, t), +bound: Wire.Bounded(n, limit), +width: MNat.le(limit, Lemmas.pow2(32n)),
    +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    ready: {Hp.decode.ready(st) == True{} : Bool}, rd_name: NameReader(a, index, st, name), payload: Payload(huff, count, tree, value),
    header: Int.Decodes(Tag.byte(tag(mode), index), Tag.mask(tag(mode)), index, Span.at(t, n, i), Span.at(t, n, Window.next(Tag.text(tag(mode), index), i))) &
      Window.prior(n, t, Window.next(Tag.text(tag(mode), index), i), before ++ Tag.text(tag(mode), index), (a ++ Literal.text(huff, count, tree)) ++ after)) ->
    Read.ReadResult(Tag.text(tag(mode), index) ++ (a ++ Literal.text(huff, count, tree)), before, after, n, t, i,
      st, next(mode, name, value, st), Some{field(mode, name, value)}, seen):
  (wire, prior) = header
  +s = Tag.text(tag(mode), index)
  +j = Window.next(s, i)
  +prefix = before ++ s
  +b = Literal.text(huff, count, tree)
  field.body(mode, index, st, name, value, seen, a, b, n, t, i, before, after, ready, wire,
    body.name(a, index, st, name, value, huff, count, tree, n, t, j, prefix, after, limit, canon, bound, width, total, payload,
      rd_name(n, t, j, prefix, b ++ after, limit, canon, bound, width, total, unfuse(n, t, j, prefix, a, b, after, prior))))

def field.reader(+mode: LiteralMode, +index: U32, +st: Hp.State, +name: String, +value: String, +seen: Bool,
    +a: String, +huff: Bool, +count: U32, +tree: Tree.Tree<U32>,
    ready: {Hp.decode.ready(st) == True{} : Bool}, rd_name: NameReader(a, index, st, name), payload: Payload(huff, count, tree, value)) ->
    Read.Reader(Tag.text(tag(mode), index) ++ (a ++ Literal.text(huff, count, tree)), st, next(mode, name, value, st), Some{field(mode, name, value)}, seen):
  +n => +t => +i => +before => +after => +limit => +canon => +bound => +width => +total => prior =>
    field.prefix(mode, index, st, name, value, seen, a, huff, count, tree, n, t, i, before, after, limit, canon, bound, width, total, ready, rd_name, payload,
      Consume.take.tag(tag(mode), index, t, n, i, limit, before, (a ++ Literal.text(huff, count, tree)) ++ after, width, Read.block.bound(n, limit, bound), total,
        unfuse(n, t, i, before, Tag.text(tag(mode), index), a ++ Literal.text(huff, count, tree), after, prior)))
