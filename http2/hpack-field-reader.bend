import Base
import ./hpack.bend as Hp
import ./hpack-cursor-span.bend as Span
import ./hpack-representation-wire.bend as Tag
import ./hpack-step-round.bend as Step
import ./hpack-tag-window.bend as Window
import ./hpack-wire-consume.bend as Consume
import ./hpack-integer-span.bend as Int
import ./frame-bytes-proof.bend as Wire
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def ReadResult(+s: String, +before: String, +after: String, +n: U32, +t: Tree.Tree<U32>, +i: U32,
    +st: Hp.State, +next: Hp.State, +field: Maybe<&2, Hp.Field>, +seen: Bool) -> Type:
  {Hp.decode.one(Span.at(t, n, i), st, seen) == Some{Hp.Step{next, Span.at(t, n, Window.next(s, i)), field}} : Maybe<&1, Hp.Step>} &
  Window.prior(n, t, Window.next(s, i), before ++ s, after)

def Reader(+s: String, +st: Hp.State, +next: Hp.State, +field: Maybe<&2, Hp.Field>, +seen: Bool) -> Type:
  @+n: U32 -> @+t: Tree.Tree<U32> -> @+i: U32 -> @+before: String -> @+after: String -> @+limit: Nat ->
    @+canonical: Wire.Canon(n, t) -> @+bound: Wire.Bounded(n, limit) -> @+width: MNat.le(limit, Lemmas.pow2(32n)) ->
    @+total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat} -> Window.prior(n, t, i, before, s ++ after) ->
    ReadResult(s, before, after, n, t, i, st, next, field, seen)

def block.bound(+n: U32, +limit: Nat, bound: Wire.Bounded(n, limit)) -> MNat.lt(U32.to_nat(n), limit):
  MNat.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), limit, MNat.le_add_right(U32.to_nat(n), 3n), bound)

def indexed.step(+index: U32, +st: Hp.State, +f: Hp.Field, +seen: Bool, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String,
    ready: {Hp.decode.ready(st) == True{} : Bool}, key: {Hp.indexed(index, st) == Some{f} : Maybe<&2, Hp.Field>},
    got: Int.Decodes(Tag.byte(Tag.Indexed{}, index), 127, index, Span.at(t, n, i), Span.at(t, n, Window.next(Tag.text(Tag.Indexed{}, index), i))) &
      Window.prior(n, t, Window.next(Tag.text(Tag.Indexed{}, index), i), before ++ Tag.text(Tag.Indexed{}, index), after)) ->
    ReadResult(Tag.text(Tag.Indexed{}, index), before, after, n, t, i, st, st, Some{f}, seen):
  (wire, rest) = got
  (Step.one.indexed(index, st, f, Span.at(t, n, i), Span.at(t, n, Window.next(Tag.text(Tag.Indexed{}, index), i)), seen,
    wire, ready, Tag.dispatch(Tag.Indexed{}, index, Tag.low(Tag.Indexed{}, index)), key), rest)

def indexed(+index: U32, +st: Hp.State, +f: Hp.Field, +seen: Bool,
    ready: {Hp.decode.ready(st) == True{} : Bool}, key: {Hp.indexed(index, st) == Some{f} : Maybe<&2, Hp.Field>}) ->
    Reader(Tag.text(Tag.Indexed{}, index), st, st, Some{f}, seen):
  +n => +t => +i => +before => +after => +limit => +canonical => +bound => +width => +total => prior =>
    indexed.step(index, st, f, seen, n, t, i, before, after, ready, key,
      Consume.take.tag(Tag.Indexed{}, index, t, n, i, limit, before, after, width, block.bound(n, limit, bound), total, prior))
