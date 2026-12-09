import Base
import ./hpack.bend as Hp
import ./hpack-integer-span.bend as Int
import ./hpack-representation-wire.bend as Wire

# Keep cursor and table equations separate from the packed buffer proofs.
def indexed(+byte: U32, +index: U32, +st: Hp.State, +f: Hp.Field, -c: Hp.Cursor, -end: Hp.Cursor, +seen: Bool,
    ready: {Hp.decode.ready(st) == True{} : Bool},
    integer: {Hp.integer.after(byte, 127, c) == Some{(end, index)} : Maybe<&1, Hp.Cursor & U32>},
    field: {Hp.indexed(index, st) == Some{f} : Maybe<&2, Hp.Field>}) ->
    {Hp.decode.representation(0, byte, c, st, seen) == Some{Hp.Step{st, end, Some{f}}} : Maybe<&1, Hp.Step>}:
  %Equal.sym(Bool, Hp.decode.ready(st), True{}, ready) :
    {Maybe.bind(&1, Unit, Hp.Step, Hp.within(_), u => Hp.decode.indexed(byte, st, c)) == Some{Hp.Step{st, end, Some{f}}} : Maybe<&1, Hp.Step>}
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.integer.after(byte, 127, c), Some{(end, index)}, integer) :
    {Hp.with_taken(Hp.Step, _, cursor => i => Hp.decode.indexed.field(Hp.indexed(i, st), st, cursor)) == Some{Hp.Step{st, end, Some{f}}} : Maybe<&1, Hp.Step>}
  %Equal.sym(Maybe<&2, Hp.Field>, Hp.indexed(index, st), Some{f}, field) :
    {Hp.decode.indexed.field(_, st, end) == Some{Hp.Step{st, end, Some{f}}} : Maybe<&1, Hp.Step>}
  {==}

def literal(+byte: U32, +mask: U32, +index: U32, +mode: U32, +st: Hp.State, +n: String, +v: String,
    -c: Hp.Cursor, -first: Hp.Cursor, -second: Hp.Cursor, -end: Hp.Cursor,
    integer: {Hp.integer.after(byte, mask, c) == Some{(first, index)} : Maybe<&1, Hp.Cursor & U32>},
    name: {Hp.name.read(index, st, first) == Some{(second, n)} : Maybe<&1, Hp.Cursor & String>},
    value: {Hp.literal(second) == Some{(end, v)} : Maybe<&1, Hp.Cursor & String>}) ->
    {Hp.decode.literal(byte, mask, mode, st, c) == Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{n, v, mode}, st, end) : Maybe<&1, Hp.Step>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.integer.after(byte, mask, c), Some{(first, index)}, integer) :
    {Hp.with_taken(Hp.Step, _, cursor => i => Hp.with_text(Hp.Step, Hp.name.read(i, st, cursor), cursor => +name =>
      Hp.with_text(Hp.Step, Hp.literal(cursor), cursor => val => Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, val, mode}, st, cursor)))) ==
      Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{n, v, mode}, st, end) : Maybe<&1, Hp.Step>}
  %Equal.sym(Maybe<&1, Hp.Cursor & String>, Hp.name.read(index, st, first), Some{(second, n)}, name) :
    {Hp.with_text(Hp.Step, _, cursor => +name => Hp.with_text(Hp.Step, Hp.literal(cursor), cursor => val =>
      Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{name, val, mode}, st, cursor))) ==
      Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{n, v, mode}, st, end) : Maybe<&1, Hp.Step>}
  %Equal.sym(Maybe<&1, Hp.Cursor & String>, Hp.literal(second), Some{(end, v)}, value) :
    {Hp.with_text(Hp.Step, _, cursor => val => Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{n, val, mode}, st, cursor)) ==
      Hp.decode.literal.finish(U32.is_eq(mode, 0), Hp.Field{n, v, mode}, st, end) : Maybe<&1, Hp.Step>}
  {==}

def ready(+st: Hp.State, -out: Maybe<&1, Hp.Step>, ok: {Hp.decode.ready(st) == True{} : Bool}) ->
    {Maybe.bind(&1, Unit, Hp.Step, Hp.within(Hp.decode.ready(st)), u => out) == out : Maybe<&1, Hp.Step>}:
  %Equal.sym(Bool, Hp.decode.ready(st), True{}, ok) :
    {Maybe.bind(&1, Unit, Hp.Step, Hp.within(_), u => out) == out : Maybe<&1, Hp.Step>}
  {==}

def unindexed(+byte: U32, +mode: U32, +st: Hp.State, -c: Hp.Cursor, +seen: Bool, -out: Maybe<&1, Hp.Step>,
    ok: {Hp.decode.ready(st) == True{} : Bool},
    flag: {Bool.pick(U32, U32.is_ne(U32.and(byte, 16), 0), 2, 1) == mode : U32},
    step: {Hp.decode.literal(byte, 15, mode, st, c) == out : Maybe<&1, Hp.Step>}) ->
    {Hp.decode.representation(3, byte, c, st, seen) == out : Maybe<&1, Hp.Step>}:
  %Equal.sym(U32, Bool.pick(U32, U32.is_ne(U32.and(byte, 16), 0), 2, 1), mode, flag) :
    {Maybe.bind(&1, Unit, Hp.Step, Hp.within(Hp.decode.ready(st)), u => Hp.decode.literal(byte, 15, _, st, c)) == out : Maybe<&1, Hp.Step>}
  %Equal.sym(Maybe<&1, Hp.Step>, Hp.decode.literal(byte, 15, mode, st, c), out, step) :
    {Maybe.bind(&1, Unit, Hp.Step, Hp.within(Hp.decode.ready(st)), u => _) == out : Maybe<&1, Hp.Step>}
  ready(st, out, ok)

def update(+byte: U32, +n: U32, +st: Hp.State, -c: Hp.Cursor, -end: Hp.Cursor,
    integer: {Hp.integer.after(byte, 31, c) == Some{(end, n)} : Maybe<&1, Hp.Cursor & U32>}) ->
    {Hp.decode.representation(2, byte, c, st, False{}) == Hp.decode.update.value(n, st, end) : Maybe<&1, Hp.Step>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.integer.after(byte, 31, c), Some{(end, n)}, integer) :
    {Hp.with_taken(Hp.Step, _, cursor => size => Hp.decode.update.value(size, st, cursor)) == Hp.decode.update.value(n, st, end) : Maybe<&1, Hp.Step>}
  {==}

def one.update(+n: U32, +st: Hp.State, -start: Hp.Cursor, -end: Hp.Cursor,
    dec: Int.Decodes(Wire.byte(Wire.Resize{}, n), 31, n, start, end),
    which: {Hp.decode.kind(Wire.byte(Wire.Resize{}, n)) == 2 : U32}) ->
    {Hp.decode.one(start, st, False{}) == Hp.decode.update.value(n, st, end) : Maybe<&1, Hp.Step>}:
  (next, (head, int)) = dec
  +byte = Wire.byte(Wire.Resize{}, n)
  Wire.one(Wire.Resize{}, n, st, start, next, False{}, Hp.decode.update.value(n, st, end), head, which, update(byte, n, st, next, end, int))

def one.indexed(+index: U32, +st: Hp.State, +f: Hp.Field, -start: Hp.Cursor, -end: Hp.Cursor, +seen: Bool,
    dec: Int.Decodes(Wire.byte(Wire.Indexed{}, index), 127, index, start, end),
    ready: {Hp.decode.ready(st) == True{} : Bool},
    which: {Hp.decode.kind(Wire.byte(Wire.Indexed{}, index)) == 0 : U32},
    field: {Hp.indexed(index, st) == Some{f} : Maybe<&2, Hp.Field>}) ->
    {Hp.decode.one(start, st, seen) == Some{Hp.Step{st, end, Some{f}}} : Maybe<&1, Hp.Step>}:
  (next, (head, int)) = dec
  +byte = Wire.byte(Wire.Indexed{}, index)
  Wire.one(Wire.Indexed{}, index, st, start, next, seen, Some{Hp.Step{st, end, Some{f}}}, head, which,
    indexed(byte, index, st, f, next, end, seen, ready, int, field))

def literal_name(+st: Hp.State, -c: Hp.Cursor, -end: Hp.Cursor, +name: String,
    read: {Hp.literal(c) == Some{(end, name)} : Maybe<&1, Hp.Cursor & String>}) ->
    {Hp.name.read(0, st, c) == Some{(end, name)} : Maybe<&1, Hp.Cursor & String>}:
  read

def insert(+byte: U32, +st: Hp.State, -c: Hp.Cursor, +seen: Bool, -out: Maybe<&1, Hp.Step>,
    ok: {Hp.decode.ready(st) == True{} : Bool},
    step: {Hp.decode.literal(byte, 63, 0, st, c) == out : Maybe<&1, Hp.Step>}) ->
    {Hp.decode.representation(1, byte, c, st, seen) == out : Maybe<&1, Hp.Step>}:
  %Equal.sym(Maybe<&1, Hp.Step>, Hp.decode.literal(byte, 63, 0, st, c), out, step) :
    {Maybe.bind(&1, Unit, Hp.Step, Hp.within(Hp.decode.ready(st)), u => _) == out : Maybe<&1, Hp.Step>}
  ready(st, out, ok)

def resized(+n: U32, +xs: List<&2, Hp.Field>, +used: U32, +capacity: U32, +allowed: U32,
    +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, -c: Hp.Cursor,
    ok: {Bool.and(U32.is_le(n, allowed), Hp.decode.min(minimum, n)) == True{} : Bool}) ->
    {Hp.decode.update.value(n, Hp.State{xs, used, capacity, allowed, pending, minimum}, c) ==
      Hp.decode.updated(n, Hp.State{xs, used, capacity, allowed, pending, minimum}, c) : Maybe<&1, Hp.Step>}:
  %Equal.sym(Bool, Bool.and(U32.is_le(n, allowed), Hp.decode.min(minimum, n)), True{}, ok) :
    {Hp.decode.update.valid(_, n, Hp.State{xs, used, capacity, allowed, pending, minimum}, c) ==
      Hp.decode.updated(n, Hp.State{xs, used, capacity, allowed, pending, minimum}, c) : Maybe<&1, Hp.Step>}
  {==}
