import Base
import ./hpack.bend as Hp
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def take(+t: Tree.Tree<U32>, +i: U32, +len: U32,
    within: {U32.is_lt(i, len) == True{} : Bool}) ->
    {Hp.take(Hp.Cursor{Bytes.Bytes{len, Tree.reify(U32, t)}, i, len}) ==
      Some{(Hp.Cursor{Bytes.Bytes{len, Tree.reify(U32, t)}, U32.add(i, 1), len}, Packed.peek(t, i))} : Maybe<&1, Hp.Cursor & U32>}:
  %Equal.sym(Bool, U32.is_lt(i, len), True{}, within) :
    {Hp.take.of(Bytes.get.if(_, len, Tree.reify(U32, t), i), i, len) ==
      Some{(Hp.Cursor{Bytes.Bytes{len, Tree.reify(U32, t)}, U32.add(i, 1), len}, Packed.peek(t, i))} : Maybe<&1, Hp.Cursor & U32>}
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), Hub.peek(t, i)) :
    {Hp.take.of(Bytes.get.some(len, _), i, len) ==
      Some{(Hp.Cursor{Bytes.Bytes{len, Tree.reify(U32, t)}, U32.add(i, 1), len}, Packed.peek(t, i))} : Maybe<&1, Hp.Cursor & U32>}
  {==}

def literal(+huff: Bool, -b: Bytes.Bytes, -part: Bytes.Bytes, +text: String, +at: U32, +count: U32, +len: U32,
    fits: {Bytes.fits(len, at, count) == True{} : Bool}, slice: {Bytes.slice(b, at, count) == (b, part) : Bytes.Bytes & Bytes.Bytes},
    decoded: {Hp.literal.decoded(huff, part) == Some{text} : Maybe<&2, String>}) ->
    {Hp.literal.bytes(huff, Hp.Cursor{b, at, len}, count) ==
      Some{(Hp.Cursor{b, U32.add(at, count), len}, text)} : Maybe<&1, Hp.Cursor & String>}:
  %Equal.sym(Bool, Bytes.fits(len, at, count), True{}, fits) :
    {Hp.literal.fits(_, huff, b, at, count, len) == Some{(Hp.Cursor{b, U32.add(at, count), len}, text)} : Maybe<&1, Hp.Cursor & String>}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(b, at, count), (b, part), slice) :
    {Hp.literal.slice(_, huff, at, count, len) == Some{(Hp.Cursor{b, U32.add(at, count), len}, text)} : Maybe<&1, Hp.Cursor & String>}
  %Equal.sym(Maybe<&2, String>, Hp.literal.decoded(huff, part), Some{text}, decoded) :
    {Hp.literal.result(_, b, at, count, len) == Some{(Hp.Cursor{b, U32.add(at, count), len}, text)} : Maybe<&1, Hp.Cursor & String>}
  {==}

def literal.read(+first: U32, +count: U32, +text: String, -c: Hp.Cursor, -start: Hp.Cursor, -payload: Hp.Cursor, -next: Hp.Cursor,
    header: {Hp.take(c) == Some{(start, first)} : Maybe<&1, Hp.Cursor & U32>},
    int: {Hp.integer.after(first, 127, start) == Some{(payload, count)} : Maybe<&1, Hp.Cursor & U32>},
    body: {Hp.literal.bytes(U32.is_ne(U32.and(first, 128), 0), payload, count) == Some{(next, text)} : Maybe<&1, Hp.Cursor & String>}) ->
    {Hp.literal(c) == Some{(next, text)} : Maybe<&1, Hp.Cursor & String>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.take(c), Some{(start, first)}, header) :
    {Hp.with_taken(Hp.Cursor & String, _, cursor => +byte =>
        Hp.with_taken(Hp.Cursor & String, Hp.integer.after(byte, 127, cursor), cursor => size =>
          Hp.literal.bytes(U32.is_ne(U32.and(byte, 128), 0), cursor, size))) == Some{(next, text)} : Maybe<&1, Hp.Cursor & String>}
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.integer.after(first, 127, start), Some{(payload, count)}, int) :
    {Hp.with_taken(Hp.Cursor & String, _, cursor => size => Hp.literal.bytes(U32.is_ne(U32.and(first, 128), 0), cursor, size)) ==
      Some{(next, text)} : Maybe<&1, Hp.Cursor & String>}
  body
