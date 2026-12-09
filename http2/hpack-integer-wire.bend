import Base
import ./hpack.bend as Hp
import ./hpack-prefix-proof.bend as Prefix
import ./hpack-integer-tail-round.bend as Tail
import ./hpack-integer-init.bend as Init
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def text(small: Bool, +prefix: U32, +mask: U32, +value: U32) -> String:
  match small:
    case True{}: SCon{Chr{U32.or(prefix, value)}, SNil{}}
    case False{}: SCon{Chr{U32.or(prefix, mask)}, Hp.integer.tail(5n, U32.sub(value, mask), True{})}

def packed(small: Bool, +prefix: U32, +mask: U32, +value: U32) ->
    {Hp.integer.encoded(small, prefix, mask, value) == Bytes.from_string(text(small, prefix, mask, value)) : Bytes.Bytes}:
  match small:
    case True{}: {==}
    case False{}: {==}

def wide(+lim: Nat, width: MNat.le(lim, Lemmas.pow2(32n))) -> MNat.le(lim, Lemmas.pow2(Init.bits(5n))):
  MNat.le_trans(lim, Lemmas.pow2(32n), Lemmas.pow2(Init.bits(5n)), width, Packed.pow2_le(32n, Init.bits(5n), {==}))

def full(+prefix: U32, +mask: U32, +value: U32, +top: U32, +lim: Nat, -c: Hp.Cursor, -end: Hp.Cursor,
    +max_eq: {top == 4294967295 : U32}, ge: MNat.le(U32.to_nat(mask), U32.to_nat(value)),
    low: {U32.and(U32.or(prefix, mask), mask) == mask : U32},
    room: MNat.lt(U32.to_nat(U32.sub(value, mask)), lim), upper: MNat.lt(U32.to_nat(value), lim),
    +width: MNat.le(lim, Lemmas.pow2(32n)), read: Tail.Reads(Hp.integer.tail(5n, U32.sub(value, mask), True{}), c, end)) ->
    {Hp.integer.after(U32.or(prefix, mask), mask, c) == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.integer.after(U32.or(prefix, mask), mask, c), Hp.integer.done(5n, True{}, c, 0, mask), Prefix.full(prefix, mask, c, low)) :
    {_ == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}
  Tail.round(5n, True{}, U32.sub(value, mask), mask, 0, value, top, lim, c, end, max_eq,
    Init.room(4n, U32.sub(value, mask), lim, room, wide(lim, width)), Init.shifts(), upper, width, Init.start(value, mask, ge), read)

def after.take(+mask: U32, +first: U32, +value: U32, -c: Hp.Cursor, -next: Hp.Cursor, -end: Hp.Cursor,
    read: {Hp.take(c) == Some{(next, first)} : Maybe<&1, Hp.Cursor & U32>},
    decoded: {Hp.integer.after(first, mask, next) == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}) ->
    {Hp.with_taken(Hp.Cursor & U32, Hp.take(c), cursor => b => Hp.integer.after(b, mask, cursor)) == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.take(c), Some{(next, first)}, read) :
    {Hp.with_taken(Hp.Cursor & U32, _, cursor => b => Hp.integer.after(b, mask, cursor)) == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}
  decoded

def small.read(+prefix: U32, +mask: U32, +value: U32, -c: Hp.Cursor, -end: Hp.Cursor,
    fits: {U32.is_lt(value, mask) == True{} : Bool}, low: {U32.and(U32.or(prefix, value), mask) == value : U32},
    read: Tail.Reads(text(True{}, prefix, mask, value), c, end)) ->
    {Hp.with_taken(Hp.Cursor & U32, Hp.take(c), cursor => b => Hp.integer.after(b, mask, cursor)) == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}:
  (next, (first, rest)) = read
  %rest : {Hp.with_taken(Hp.Cursor & U32, Hp.take(c), cursor => b => Hp.integer.after(b, mask, cursor)) == Some{(_, value)} : Maybe<&1, Hp.Cursor & U32>}
  after.take(mask, U32.or(prefix, value), value, c, next, next, first, Prefix.small(prefix, value, mask, next, fits, low))

def full.read(+prefix: U32, +mask: U32, +value: U32, +top: U32, +lim: Nat, -c: Hp.Cursor, -end: Hp.Cursor,
    +max_eq: {top == 4294967295 : U32}, ge: MNat.le(U32.to_nat(mask), U32.to_nat(value)),
    low: {U32.and(U32.or(prefix, mask), mask) == mask : U32},
    room: MNat.lt(U32.to_nat(U32.sub(value, mask)), lim), upper: MNat.lt(U32.to_nat(value), lim), width: MNat.le(lim, Lemmas.pow2(32n)),
    read: Tail.Reads(text(False{}, prefix, mask, value), c, end)) ->
    {Hp.with_taken(Hp.Cursor & U32, Hp.take(c), cursor => b => Hp.integer.after(b, mask, cursor)) == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}:
  (next, (first, rest)) = read
  after.take(mask, U32.or(prefix, mask), value, c, next, end, first,
    full(prefix, mask, value, top, lim, next, end, max_eq, ge, low, room, upper, width, rest))
