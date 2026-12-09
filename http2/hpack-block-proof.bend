import Base
import ./hpack.bend as Hp
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def decode.end(+fuel: Nat, -c: Hp.Cursor, +st: Hp.State, +acc: List<&2, Hp.Field>, +seen: Bool) ->
    {Hp.decode.go(fuel, True{}, c, st, acc, seen) == Some{(st, List.reverse(&2, Hp.Field, acc))} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  match fuel:
    case 0n: {==}
    case 1n+p: {==}

def decode.next(+fuel: Nat, +next: Hp.State, -part: Bytes.Bytes, +at: U32, +len: U32, +field: Hp.Field, +acc: List<&2, Hp.Field>, +seen: Bool) ->
    {Hp.with_step(Maybe<&1, Hp.State & List<&2, Hp.Field>>, Hp.Step{next, Hp.Cursor{part, at, len}, Some{field}}, state => cursor => got =>
        Hp.with_end(Maybe<&1, Hp.State & List<&2, Hp.Field>>, cursor, cursor => ended =>
          Hp.with_fields(Maybe<&1, Hp.State & List<&2, Hp.Field>>, Hp.decode.add(got, acc, seen), fields => was_field =>
            Hp.decode.go(fuel, ended, cursor, state, fields, was_field)))) ==
       Hp.decode.go(fuel, U32.is_eq(at, len), Hp.Cursor{part, at, len}, next, Con{field, acc}, True{}) : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  {==}

def decode.cons(+fuel: Nat, -c: Hp.Cursor, +st: Hp.State, +acc: List<&2, Hp.Field>, +seen: Bool,
    +next: Hp.State, -part: Bytes.Bytes, +at: U32, +len: U32, +field: Hp.Field,
    step: {Hp.decode.one(c, st, seen) == Some{Hp.Step{next, Hp.Cursor{part, at, len}, Some{field}}} : Maybe<&1, Hp.Step>}) ->
    {Hp.decode.go(1n+fuel, False{}, c, st, acc, seen) ==
      Hp.decode.go(fuel, U32.is_eq(at, len), Hp.Cursor{part, at, len}, next, Con{field, acc}, True{}) : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  %Equal.sym(Maybe<&1, Hp.Step>, Hp.decode.one(c, st, seen), Some{Hp.Step{next, Hp.Cursor{part, at, len}, Some{field}}}, step) :
    {Maybe.bind(&1, Hp.Step, Hp.State & List<&2, Hp.Field>, _, s =>
        Hp.with_step(Maybe<&1, Hp.State & List<&2, Hp.Field>>, s, state => cursor => got =>
          Hp.with_end(Maybe<&1, Hp.State & List<&2, Hp.Field>>, cursor, cursor => ended =>
            Hp.with_fields(Maybe<&1, Hp.State & List<&2, Hp.Field>>, Hp.decode.add(got, acc, seen), fields => was_field =>
              Hp.decode.go(fuel, ended, cursor, state, fields, was_field))))) ==
       Hp.decode.go(fuel, U32.is_eq(at, len), Hp.Cursor{part, at, len}, next, Con{field, acc}, True{}) : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
  decode.next(fuel, next, part, at, len, field, acc, seen)

def encode.cons(+field: Hp.Field, +tail: List<&2, Hp.Field>, +huff: Bool, +st: Hp.State, -acc: List<&1, Bytes.Bytes>, +next: Hp.State, -b: Bytes.Bytes,
    step: {Hp.encode.field(field, huff, st) == Some{(next, b)} : Maybe<&1, Hp.State & Bytes.Bytes>}) ->
    {Hp.encode.go(Con{field, tail}, huff, st, acc) == Hp.encode.go(tail, huff, next, Con{b, acc}) : Maybe<&1, Hp.State & List<&1, Bytes.Bytes>>}:
  %Equal.sym(Maybe<&1, Hp.State & Bytes.Bytes>, Hp.encode.field(field, huff, st), Some{(next, b)}, step) :
    {Maybe.bind(&1, Hp.State & Bytes.Bytes, Hp.State & List<&1, Bytes.Bytes>, _, pair =>
      Hp.with_encoded(Maybe<&1, Hp.State & List<&1, Bytes.Bytes>>, pair, state => bytes =>
        Hp.encode.go(tail, huff, state, Con{bytes, acc}))) ==
      Hp.encode.go(tail, huff, next, Con{b, acc}) : Maybe<&1, Hp.State & List<&1, Bytes.Bytes>>}
  {==}
