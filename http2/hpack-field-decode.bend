import Base
import ./hpack.bend as Hp
import ./hpack-integer-span.bend as Int
import ./hpack-representation-wire.bend as Tag
import ./hpack-step-round.bend as Step

def Text(+index: U32, +st: Hp.State, +name: String, +value: String, -start: Hp.Cursor, -end: Hp.Cursor) -> Type:
  &next: Hp.Cursor -> {Hp.name.read(index, st, start) == Some{(next, name)} : Maybe<&1, Hp.Cursor & String>} &
    {Hp.literal(next) == Some{(end, value)} : Maybe<&1, Hp.Cursor & String>}

def literal(+tag: Tag.Tag, +index: U32, +st: Hp.State, +n: String, +v: String,
    -first: Hp.Cursor, -body: Hp.Cursor, -end: Hp.Cursor,
    integer: {Hp.integer.after(Tag.byte(tag, index), Tag.mask(tag), first) == Some{(body, index)} : Maybe<&1, Hp.Cursor & U32>},
    text: Text(index, st, n, v, body, end)) ->
    {Hp.decode.literal(Tag.byte(tag, index), Tag.mask(tag), Tag.mode(tag), st, first) ==
      Hp.decode.literal.finish(U32.is_eq(Tag.mode(tag), 0), Hp.Field{n, v, Tag.mode(tag)}, st, end) : Maybe<&1, Hp.Step>}:
  (name_end, (name, value)) = text
  Step.literal(Tag.byte(tag, index), Tag.mask(tag), index, Tag.mode(tag), st, n, v, first, body, name_end, end, integer, name, value)

def insert(+index: U32, +st: Hp.State, +n: String, +v: String, -start: Hp.Cursor, -body: Hp.Cursor, -end: Hp.Cursor, +seen: Bool,
    ready: {Hp.decode.ready(st) == True{} : Bool}, which: {Hp.decode.kind(Tag.byte(Tag.Insert{}, index)) == 1 : U32},
    wire: Int.Decodes(Tag.byte(Tag.Insert{}, index), 63, index, start, body), text: Text(index, st, n, v, body, end)) ->
    {Hp.decode.one(start, st, seen) == Some{Hp.Step{Hp.table.insert(Hp.Field{n, v, 0}, st), end, Some{Hp.Field{n, v, 0}}}} : Maybe<&1, Hp.Step>}:
  (first, (read, integer)) = wire
  +byte = Tag.byte(Tag.Insert{}, index)
  -out : Maybe<&1, Hp.Step> = Some{Hp.Step{Hp.table.insert(Hp.Field{n, v, 0}, st), end, Some{Hp.Field{n, v, 0}}}}
  Tag.one(Tag.Insert{}, index, st, start, first, seen, out, read, which,
    Step.insert(byte, st, first, seen, out, ready, literal(Tag.Insert{}, index, st, n, v, first, body, end, integer, text)))

def unindexed(+tag: Tag.Tag, +index: U32, +st: Hp.State, +n: String, +v: String,
    -start: Hp.Cursor, -body: Hp.Cursor, -end: Hp.Cursor, +seen: Bool,
    ready: {Hp.decode.ready(st) == True{} : Bool}, which: {Hp.decode.kind(Tag.byte(tag, index)) == Tag.kind(tag) : U32},
    route: {Tag.kind(tag) == 3 : U32}, width: {Tag.mask(tag) == 15 : U32},
    mode: {Bool.pick(U32, U32.is_ne(U32.and(Tag.byte(tag, index), 16), 0), 2, 1) == Tag.mode(tag) : U32},
    wire: Int.Decodes(Tag.byte(tag, index), Tag.mask(tag), index, start, body), text: Text(index, st, n, v, body, end)) ->
    {Hp.decode.one(start, st, seen) == Hp.decode.literal.finish(U32.is_eq(Tag.mode(tag), 0), Hp.Field{n, v, Tag.mode(tag)}, st, end) : Maybe<&1, Hp.Step>}:
  (first, (read, integer)) = wire
  +byte = Tag.byte(tag, index)
  +m = Tag.mode(tag)
  -out = Hp.decode.literal.finish(U32.is_eq(m, 0), Hp.Field{n, v, m}, st, end)
  Tag.one(tag, index, st, start, first, seen, out, read, which,
    (%Equal.sym(U32, Tag.kind(tag), 3, route) : {Hp.decode.representation(_, byte, first, st, seen) == out : Maybe<&1, Hp.Step>}
     Step.unindexed(byte, m, st, first, seen, out, ready, mode,
       (%width : {Hp.decode.literal(byte, _, m, st, first) == out : Maybe<&1, Hp.Step>}
        literal(tag, index, st, n, v, first, body, end, integer, text)))))
