import Base
import ./hpack.bend as Hp
import ./hpack-cursor-span.bend as Span
import ./hpack-integer-span.bend as Read
import ./hpack-integer-wire.bend as Int
import ./hpack-prefix-proof.bend as Prefix
import ./hpack-tag-proof.bend as Tag
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

type Tag is Data:
  Indexed{}
  Insert{}
  Resize{}
  Never{}
  Plain{}

def prefix(tag: Tag) -> U32:
  match tag:
    case Indexed{}: 128
    case Insert{}: 64
    case Resize{}: 32
    case Never{}: 16
    case Plain{}: 0

def mask(tag: Tag) -> U32:
  match tag:
    case Indexed{}: 127
    case Insert{}: 63
    case Resize{}: 31
    case Never{}: 15
    case Plain{}: 15

def kind(tag: Tag) -> U32:
  match tag:
    case Indexed{}: 0
    case Insert{}: 1
    case Resize{}: 2
    case Never{}: 3
    case Plain{}: 3

def mode(tag: Tag) -> U32:
  match tag:
    case Indexed{}: 0
    case Insert{}: 0
    case Resize{}: 0
    case Never{}: 2
    case Plain{}: 1

def octet(+tag: Tag) -> {U32.is_lt(prefix(tag), 256) == True{} : Bool} & {U32.is_lt(mask(tag), 256) == True{} : Bool}:
  match tag:
    case Indexed{}: ({==}, {==})
    case Insert{}: ({==}, {==})
    case Resize{}: ({==}, {==})
    case Never{}: ({==}, {==})
    case Plain{}: ({==}, {==})

def small(+tag: Tag, +value: U32) -> Bool:
  U32.is_lt(value, mask(tag))

def text(+tag: Tag, +value: U32) -> String:
  Int.text(small(tag, value), prefix(tag), mask(tag), value)

def number(+tag: Tag, +value: U32) -> U32:
  Read.part(small(tag, value), mask(tag), value)

def byte(+tag: Tag, +value: U32) -> U32:
  U32.or(prefix(tag), number(tag, value))

def Low(+tag: Tag, +value: U32) -> Data:
  {U32.and(number(tag, value), mask(tag)) == number(tag, value) : U32}

def low(tag: Tag, +value: U32) -> Low(tag, value):
  match tag:
    case Indexed{}: Tag.low(U32.is_lt(value, 127), 7, 127, value, {==}, {==}, {==}, {==})
    case Insert{}: Tag.low(U32.is_lt(value, 63), 6, 63, value, {==}, {==}, {==}, {==})
    case Resize{}: Tag.low(U32.is_lt(value, 31), 5, 31, value, {==}, {==}, {==}, {==})
    case Never{}: Tag.low(U32.is_lt(value, 15), 4, 15, value, {==}, {==}, {==}, {==})
    case Plain{}: Tag.low(U32.is_lt(value, 15), 4, 15, value, {==}, {==}, {==}, {==})

def clear(+tag: Tag) -> {U32.and(prefix(tag), mask(tag)) == 0 : U32}:
  match tag:
    case Indexed{}: {==}
    case Insert{}: {==}
    case Resize{}: {==}
    case Never{}: {==}
    case Plain{}: {==}

def packed(+tag: Tag, +value: U32, +t: Tree.Tree<U32>, +len: U32, +i: U32, +limit: Nat,
    bound: MNat.lt(U32.to_nat(len), limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.le(Nat.add(String.length(text(tag, value)), U32.to_nat(i)), U32.to_nat(len)),
    span: Packed.Reads(text(tag, value), t, i)) ->
    Read.Decodes(byte(tag, value), mask(tag), value, Span.at(t, len, i), Span.at(t, len, Packed.advance(String.length(text(tag, value)), i))):
  +p = prefix(tag)
  +m = mask(tag)
  Read.packed(small(tag, value), p, m, value, t, len, i, limit, {==},
    Prefix.masked(p, number(tag, value), m, clear(tag), low(tag, value)), bound, width, room, span)

def kind.indexed(+byte: U32, h: {U32.is_ne(U32.and(byte, 128), 0) == True{} : Bool}) -> {Hp.decode.kind(byte) == 0 : U32}:
  %Equal.sym(Bool, U32.is_ne(U32.and(byte, 128), 0), True{}, h) :
    {Bool.pick(U32, _, 0, Bool.pick(U32, U32.is_ne(U32.and(byte, 64), 0), 1, Bool.pick(U32, U32.is_ne(U32.and(byte, 32), 0), 2, 3))) == 0 : U32}
  {==}

def kind.insert(+byte: U32, h: {U32.is_ne(U32.and(byte, 128), 0) == False{} : Bool}, m: {U32.is_ne(U32.and(byte, 64), 0) == True{} : Bool}) -> {Hp.decode.kind(byte) == 1 : U32}:
  %Equal.sym(Bool, U32.is_ne(U32.and(byte, 128), 0), False{}, h) :
    {Bool.pick(U32, _, 0, Bool.pick(U32, U32.is_ne(U32.and(byte, 64), 0), 1, Bool.pick(U32, U32.is_ne(U32.and(byte, 32), 0), 2, 3))) == 1 : U32}
  %Equal.sym(Bool, U32.is_ne(U32.and(byte, 64), 0), True{}, m) :
    {Bool.pick(U32, _, 1, Bool.pick(U32, U32.is_ne(U32.and(byte, 32), 0), 2, 3)) == 1 : U32}
  {==}

def dispatch(tag: Tag, +value: U32, +low: Low(tag, value)) -> {Hp.decode.kind(byte(tag, value)) == kind(tag) : U32}:
  match tag:
    case Indexed{}:
      +b = number(Indexed{}, value)
      kind.indexed(byte(Indexed{}, value), Tag.keep(128, b, 127, 128, low, {==}))
    case Insert{}:
      +b = number(Insert{}, value)
      kind.insert(byte(Insert{}, value), Tag.keep(64, b, 63, 128, low, {==}), Tag.keep(64, b, 63, 64, low, {==}))
    case Resize{}:
      +b = number(Resize{}, value)
      Tag.kind(byte(Resize{}, value), False{}, False{}, True{}, Tag.keep(32, b, 31, 128, low, {==}),
        Tag.keep(32, b, 31, 64, low, {==}), Tag.keep(32, b, 31, 32, low, {==}))
    case Never{}:
      +b = number(Never{}, value)
      Tag.kind(byte(Never{}, value), False{}, False{}, False{}, Tag.keep(16, b, 15, 128, low, {==}),
        Tag.keep(16, b, 15, 64, low, {==}), Tag.keep(16, b, 15, 32, low, {==}))
    case Plain{}:
      +b = number(Plain{}, value)
      Tag.kind(byte(Plain{}, value), False{}, False{}, False{}, Tag.keep(0, b, 15, 128, low, {==}),
        Tag.keep(0, b, 15, 64, low, {==}), Tag.keep(0, b, 15, 32, low, {==}))

def flag.mode(+byte: U32, +has: Bool,
    e: {U32.is_ne(U32.and(byte, 16), 0) == has : Bool}) ->
    {Bool.pick(U32, U32.is_ne(U32.and(byte, 16), 0), 2, 1) == Bool.pick(U32, has, 2, 1) : U32}:
  %e : {Bool.pick(U32, U32.is_ne(U32.and(byte, 16), 0), 2, 1) == Bool.pick(U32, _, 2, 1) : U32}
  {==}

def mode.never(+value: U32, low: Low(Never{}, value)) ->
    {Bool.pick(U32, U32.is_ne(U32.and(byte(Never{}, value), 16), 0), 2, 1) == 2 : U32}:
  flag.mode(byte(Never{}, value), True{}, Tag.keep(16, number(Never{}, value), 15, 16, low, {==}))

def mode.plain(+value: U32, low: Low(Plain{}, value)) ->
    {Bool.pick(U32, U32.is_ne(U32.and(byte(Plain{}, value), 16), 0), 2, 1) == 1 : U32}:
  flag.mode(byte(Plain{}, value), False{}, Tag.keep(0, number(Plain{}, value), 15, 16, low, {==}))

def one(+tag: Tag, +value: U32, +st: Hp.State, -start: Hp.Cursor, -next: Hp.Cursor, +seen: Bool, -out: Maybe<&1, Hp.Step>,
    got: {Hp.take(start) == Some{(next, byte(tag, value))} : Maybe<&1, Hp.Cursor & U32>},
    which: {Hp.decode.kind(byte(tag, value)) == kind(tag) : U32},
    result: {Hp.decode.representation(kind(tag), byte(tag, value), next, st, seen) == out : Maybe<&1, Hp.Step>}) ->
    {Hp.decode.one(start, st, seen) == out : Maybe<&1, Hp.Step>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.take(start), Some{(next, byte(tag, value))}, got) :
    {Hp.with_taken(Hp.Step, _, cursor => +b => Hp.decode.representation(Hp.decode.kind(b), b, cursor, st, seen)) == out : Maybe<&1, Hp.Step>}
  %Equal.sym(U32, Hp.decode.kind(byte(tag, value)), kind(tag), which) : {Hp.decode.representation(_, byte(tag, value), next, st, seen) == out : Maybe<&1, Hp.Step>}
  result
