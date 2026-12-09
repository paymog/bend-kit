import Base
import ./hpack.bend as Hp
import ./hpack-cursor-span.bend as Span
import ./hpack-field-reader.bend as Read
import ./hpack-wire-consume.bend as Consume
import ./hpack-tag-window.bend as Window
import ./hpack-representation-wire.bend as Tag
import ./hpack-integer-span.bend as Int
import ./hpack-update-round.bend as Update
import ../lemmas/array.bend as Tree

def step(+size: U32, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +peer: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String,
    allowed: {Bool.and(U32.is_le(size, peer), Hp.decode.min(minimum, size)) == True{} : Bool},
    read: Int.Decodes(Tag.byte(Tag.Resize{}, size), 31, size, Span.at(t, n, i), Span.at(t, n, Window.next(Tag.text(Tag.Resize{}, size), i))) &
      Window.prior(n, t, Window.next(Tag.text(Tag.Resize{}, size), i), before ++ Tag.text(Tag.Resize{}, size), after)) ->
    Read.ReadResult(Tag.text(Tag.Resize{}, size), before, after, n, t, i, Hp.State{xs, used, cap, peer, pending, minimum},
      Hp.table.trimmed(Hp.table.trim(xs, size), size, peer, None{}, None{}), None{}, False{}):
  (wire, rest) = read
  (Update.one(size, xs, used, cap, peer, pending, minimum, Span.at(t, n, i), Span.at(t, n, Window.next(Tag.text(Tag.Resize{}, size), i)),
    allowed, wire, Tag.dispatch(Tag.Resize{}, size, Tag.low(Tag.Resize{}, size))), rest)

def reader(+size: U32, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +peer: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    allowed: {Bool.and(U32.is_le(size, peer), Hp.decode.min(minimum, size)) == True{} : Bool}) ->
    Read.Reader(Tag.text(Tag.Resize{}, size), Hp.State{xs, used, cap, peer, pending, minimum},
      Hp.table.trimmed(Hp.table.trim(xs, size), size, peer, None{}, None{}), None{}, False{}):
  +n => +t => +i => +before => +after => +limit => +canon => +bound => +width => +total => prior =>
    step(size, xs, used, cap, peer, pending, minimum, n, t, i, before, after, allowed,
      Consume.take.tag(Tag.Resize{}, size, t, n, i, limit, before, after, width, Read.block.bound(n, limit, bound), total, prior))
