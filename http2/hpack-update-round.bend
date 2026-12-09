import Base
import ./hpack.bend as Hp
import ./hpack-integer-span.bend as Int
import ./hpack-representation-wire.bend as Wire
import ./hpack-step-round.bend as Step
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# An update consumes bytes and fuel without marking a field as seen.
def traverse.next(+fuel: Nat, +next: Hp.State, -b: Bytes.Bytes, +at: U32, +len: U32) ->
    {Hp.with_step(Maybe<&1, Hp.State & List<&2, Hp.Field>>, Hp.Step{next, Hp.Cursor{b, at, len}, None{}}, state => cursor => field =>
       Hp.with_end(Maybe<&1, Hp.State & List<&2, Hp.Field>>, cursor, cursor => ended =>
         Hp.with_fields(Maybe<&1, Hp.State & List<&2, Hp.Field>>, Hp.decode.add(field, Nil{}, False{}), fields => seen =>
           Hp.decode.go(fuel, ended, cursor, state, fields, seen)))) ==
      Hp.decode.go(fuel, U32.is_eq(at, len), Hp.Cursor{b, at, len}, next, Nil{}, False{}) : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  {==}

def traverse(+fuel: Nat, -start: Hp.Cursor, +st: Hp.State, +next: Hp.State, -b: Bytes.Bytes, +at: U32, +len: U32,
    step: {Hp.decode.one(start, st, False{}) == Some{Hp.Step{next, Hp.Cursor{b, at, len}, None{}}} : Maybe<&1, Hp.Step>}) ->
    {Hp.decode.go(1n+fuel, False{}, start, st, Nil{}, False{}) ==
      Hp.decode.go(fuel, U32.is_eq(at, len), Hp.Cursor{b, at, len}, next, Nil{}, False{}) : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  %Equal.sym(Maybe<&1, Hp.Step>, Hp.decode.one(start, st, False{}), Some{Hp.Step{next, Hp.Cursor{b, at, len}, None{}}}, step) :
    {Maybe.bind(&1, Hp.Step, Hp.State & List<&2, Hp.Field>, _, s =>
       Hp.with_step(Maybe<&1, Hp.State & List<&2, Hp.Field>>, s, state => cursor => field =>
         Hp.with_end(Maybe<&1, Hp.State & List<&2, Hp.Field>>, cursor, cursor => ended =>
           Hp.with_fields(Maybe<&1, Hp.State & List<&2, Hp.Field>>, Hp.decode.add(field, Nil{}, False{}), fields => seen =>
             Hp.decode.go(fuel, ended, cursor, state, fields, seen))))) ==
      Hp.decode.go(fuel, U32.is_eq(at, len), Hp.Cursor{b, at, len}, next, Nil{}, False{}) : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
  traverse.next(fuel, next, b, at, len)

def decoded.from(+n: U32, r: List<&2, Hp.Field> & U32, +peer: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, -end: Hp.Cursor) ->
    {Hp.decode.updated.from(Hp.table.trimmed(r, n, peer, pending, minimum), end) ==
      Some{Hp.Step{Hp.table.trimmed(r, n, peer, None{}, None{}), end, None{}}} : Maybe<&1, Hp.Step>}:
  (+entries, +used) = r
  {==}

def decoded(+n: U32, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +peer: U32,
    +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, -start: Hp.Cursor, -end: Hp.Cursor,
    ok: {Bool.and(U32.is_le(n, peer), Hp.decode.min(minimum, n)) == True{} : Bool},
    wire: {Hp.decode.one(start, Hp.State{xs, used, cap, peer, pending, minimum}, False{}) ==
      Hp.decode.update.value(n, Hp.State{xs, used, cap, peer, pending, minimum}, end) : Maybe<&1, Hp.Step>}) ->
    {Hp.decode.one(start, Hp.State{xs, used, cap, peer, pending, minimum}, False{}) ==
      Some{Hp.Step{Hp.table.trimmed(Hp.table.trim(xs, n), n, peer, None{}, None{}), end, None{}}} : Maybe<&1, Hp.Step>}:
  +st : Hp.State = Hp.State{xs, used, cap, peer, pending, minimum}
  %Equal.sym(Maybe<&1, Hp.Step>, Hp.decode.one(start, st, False{}), Hp.decode.update.value(n, st, end), wire) :
    {_ == Some{Hp.Step{Hp.table.trimmed(Hp.table.trim(xs, n), n, peer, None{}, None{}), end, None{}}} : Maybe<&1, Hp.Step>}
  %Equal.sym(Maybe<&1, Hp.Step>, Hp.decode.update.value(n, st, end), Hp.decode.updated(n, st, end), Step.resized(n, xs, used, cap, peer, pending, minimum, end, ok)) :
    {_ == Some{Hp.Step{Hp.table.trimmed(Hp.table.trim(xs, n), n, peer, None{}, None{}), end, None{}}} : Maybe<&1, Hp.Step>}
  decoded.from(n, Hp.table.trim(xs, n), peer, pending, minimum, end)

def one(+n: U32, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +peer: U32,
    +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, -start: Hp.Cursor, -end: Hp.Cursor,
    ok: {Bool.and(U32.is_le(n, peer), Hp.decode.min(minimum, n)) == True{} : Bool},
    dec: Int.Decodes(Wire.byte(Wire.Resize{}, n), 31, n, start, end),
    which: {Hp.decode.kind(Wire.byte(Wire.Resize{}, n)) == 2 : U32}) ->
    {Hp.decode.one(start, Hp.State{xs, used, cap, peer, pending, minimum}, False{}) ==
      Some{Hp.Step{Hp.table.trimmed(Hp.table.trim(xs, n), n, peer, None{}, None{}), end, None{}}} : Maybe<&1, Hp.Step>}:
  decoded(n, xs, used, cap, peer, pending, minimum, start, end, ok,
    Step.one.update(n, Hp.State{xs, used, cap, peer, pending, minimum}, start, end, dec, which))

def cleared.from(+n: U32, r: List<&2, Hp.Field> & U32, +peer: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    -pieces: List<&1, Bytes.Bytes>) ->
    {Hp.encode.cleared(Hp.table.trimmed(r, n, peer, pending, minimum), pieces) ==
      (Hp.table.trimmed(r, n, peer, None{}, None{}), pieces) : Hp.State & List<&1, Bytes.Bytes>}:
  (+entries, +used) = r
  {==}

def cleared(+n: U32, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +peer: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    -pieces: List<&1, Bytes.Bytes>) ->
    {Hp.encode.cleared(Hp.table.resize(n, Hp.State{xs, used, cap, peer, pending, minimum}), pieces) ==
      (Hp.table.trimmed(Hp.table.trim(xs, n), n, peer, None{}, None{}), pieces) : Hp.State & List<&1, Bytes.Bytes>}:
  cleared.from(n, Hp.table.trim(xs, n), peer, pending, minimum, pieces)
