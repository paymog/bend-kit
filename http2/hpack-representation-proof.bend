import Base
import ./hpack.bend as Hp

def indexed(+first: U32, +index: U32, +st: Hp.State, +field: Hp.Field, -c: Hp.Cursor, -next: Hp.Cursor,
    read: {Hp.integer.after(first, 127, c) == Some{(next, index)} : Maybe<&1, Hp.Cursor & U32>},
    lookup: {Hp.indexed(index, st) == Some{field} : Maybe<&2, Hp.Field>}) ->
    {Hp.decode.indexed(first, st, c) == Some{Hp.Step{st, next, Some{field}}} : Maybe<&1, Hp.Step>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.integer.after(first, 127, c), Some{(next, index)}, read) :
    {Hp.with_taken(Hp.Step, _, cursor => idx => Hp.decode.indexed.field(Hp.indexed(idx, st), st, cursor)) ==
      Some{Hp.Step{st, next, Some{field}}} : Maybe<&1, Hp.Step>}
  %Equal.sym(Maybe<&2, Hp.Field>, Hp.indexed(index, st), Some{field}, lookup) :
    {Hp.decode.indexed.field(_, st, next) == Some{Hp.Step{st, next, Some{field}}} : Maybe<&1, Hp.Step>}
  {==}

def literal.value(+name: String, +value: String, +mode: U32, +st: Hp.State, -c: Hp.Cursor, -next: Hp.Cursor,
    read: {Hp.literal(c) == Some{(next, value)} : Maybe<&1, Hp.Cursor & String>}) ->
    {Hp.with_text(Hp.Step, Hp.literal(c), cursor => val => Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, val, mode}, st, cursor)) ==
      Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, value, mode}, st, next) : Maybe<&1, Hp.Step>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & String>, Hp.literal(c), Some{(next, value)}, read) :
    {Hp.with_text(Hp.Step, _, cursor => val => Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, val, mode}, st, cursor)) ==
      Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, value, mode}, st, next) : Maybe<&1, Hp.Step>}
  {==}

def literal.name(+index: U32, +name: String, +value: String, +mode: U32, +st: Hp.State, -c: Hp.Cursor, -values: Hp.Cursor, -next: Hp.Cursor,
    name_read: {Hp.name.read(index, st, c) == Some{(values, name)} : Maybe<&1, Hp.Cursor & String>},
    value_read: {Hp.literal(values) == Some{(next, value)} : Maybe<&1, Hp.Cursor & String>}) ->
    {Hp.with_text(Hp.Step, Hp.name.read(index, st, c), cursor => +n =>
       Hp.with_text(Hp.Step, Hp.literal(cursor), cursor => val => Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{n, val, mode}, st, cursor))) ==
      Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, value, mode}, st, next) : Maybe<&1, Hp.Step>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & String>, Hp.name.read(index, st, c), Some{(values, name)}, name_read) :
    {Hp.with_text(Hp.Step, _, cursor => +n =>
       Hp.with_text(Hp.Step, Hp.literal(cursor), cursor => val => Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{n, val, mode}, st, cursor))) ==
      Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, value, mode}, st, next) : Maybe<&1, Hp.Step>}
  literal.value(name, value, mode, st, values, next, value_read)

def literal(+first: U32, +mask: U32, +index: U32, +name: String, +value: String, +mode: U32, +st: Hp.State,
    -c: Hp.Cursor, -names: Hp.Cursor, -values: Hp.Cursor, -next: Hp.Cursor,
    prefix: {Hp.integer.after(first, mask, c) == Some{(names, index)} : Maybe<&1, Hp.Cursor & U32>},
    name_read: {Hp.name.read(index, st, names) == Some{(values, name)} : Maybe<&1, Hp.Cursor & String>},
    value_read: {Hp.literal(values) == Some{(next, value)} : Maybe<&1, Hp.Cursor & String>}) ->
    {Hp.decode.literal(first, mask, mode, st, c) == Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, value, mode}, st, next) : Maybe<&1, Hp.Step>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.integer.after(first, mask, c), Some{(names, index)}, prefix) :
    {Hp.with_taken(Hp.Step, _, cursor => idx =>
      Hp.with_text(Hp.Step, Hp.name.read(idx, st, cursor), cursor => +n =>
       Hp.with_text(Hp.Step, Hp.literal(cursor), cursor => val => Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{n, val, mode}, st, cursor)))) ==
      Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, value, mode}, st, next) : Maybe<&1, Hp.Step>}
  literal.name(index, name, value, mode, st, names, values, next, name_read, value_read)
