import Base
import ./hpack.bend as Hp
import ./hpack-cursor-span.bend as Span
import ./hpack-integer-tail-round.bend as Tail
import ./hpack-integer-wire.bend as Int
import ./hpack-prefix-proof.bend as Prefix
import ./huffman-round-proof.bend as Round
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def part(small: Bool, +mask: U32, +value: U32) -> U32:
  match small:
    case True{}: value
    case False{}: mask

def first(+small: Bool, +prefix: U32, +mask: U32, +value: U32) -> U32:
  U32.or(prefix, part(small, mask, value))

def Decodes(+byte: U32, +mask: U32, +value: U32, -start: Hp.Cursor, -end: Hp.Cursor) -> Type:
  &next: Hp.Cursor -> {Hp.take(start) == Some{(next, byte)} : Maybe<&1, Hp.Cursor & U32>} &
    {Hp.integer.after(byte, mask, next) == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}

def ge(+mask: U32, +value: U32, large: {U32.is_lt(value, mask) == False{} : Bool}) -> MNat.le(U32.to_nat(mask), U32.to_nat(value)):
  MNat.le_of_not_lt(U32.to_nat(value), U32.to_nat(mask),
    (%Lemmas.u32_is_lt_nat(value, mask) : {_ == False{} : Bool}; large))

def full(+prefix: U32, +mask: U32, +value: U32, +limit: Nat, -next: Hp.Cursor, -end: Hp.Cursor,
    large: {U32.is_lt(value, mask) == False{} : Bool}, low: {U32.and(U32.or(prefix, mask), mask) == mask : U32},
    lim: {limit == Lemmas.pow2(32n) : Nat}, tick: @w: U32 -> MNat.lt(U32.to_nat(w), limit),
    rem: MNat.lt(U32.to_nat(U32.sub(value, mask)), limit),
    read: Tail.Reads(Hp.integer.tail(5n, U32.sub(value, mask), True{}), next, end)) ->
    {Hp.integer.after(U32.or(prefix, mask), mask, next) == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}:
  Int.full(prefix, mask, value, 4294967295, limit, next, end, {==}, ge(mask, value, large), low,
    rem, tick(value), Round.cap_fits(limit, lim), read)

def full.u32(+prefix: U32, +mask: U32, +value: U32, -next: Hp.Cursor, -end: Hp.Cursor,
    large: {U32.is_lt(value, mask) == False{} : Bool}, low: {U32.and(U32.or(prefix, mask), mask) == mask : U32},
    read: Tail.Reads(Hp.integer.tail(5n, U32.sub(value, mask), True{}), next, end)) ->
    {Hp.integer.after(U32.or(prefix, mask), mask, next) == Some{(end, value)} : Maybe<&1, Hp.Cursor & U32>}:
  full(prefix, mask, value, Lemmas.pow2(32n), next, end, large, low, {==}, w => Lemmas.u32_to_nat_lt(w),
    Lemmas.u32_to_nat_lt(U32.sub(value, mask)), read)

def read(small: Bool, +prefix: U32, +mask: U32, +value: U32, -start: Hp.Cursor, -end: Hp.Cursor,
    route: {U32.is_lt(value, mask) == small : Bool},
    low: {U32.and(first(small, prefix, mask, value), mask) == part(small, mask, value) : U32},
    span: Tail.Reads(Int.text(small, prefix, mask, value), start, end)) ->
    Decodes(first(small, prefix, mask, value), mask, value, start, end):
  match small:
    case True{}:
      (next, (head, rest)) = span
      (next, (head,
        (%rest : {Hp.integer.after(U32.or(prefix, value), mask, next) == Some{(_, value)} : Maybe<&1, Hp.Cursor & U32>}
         Prefix.small(prefix, value, mask, next, route, low))))
    case False{}:
      (next, (head, rest)) = span
      (next, (head, full.u32(prefix, mask, value, next, end, route, low, rest)))

def packed(+small: Bool, +prefix: U32, +mask: U32, +value: U32, +t: Tree.Tree<U32>, +len: U32, +i: U32, +limit: Nat,
    route: {U32.is_lt(value, mask) == small : Bool},
    low: {U32.and(first(small, prefix, mask, value), mask) == part(small, mask, value) : U32},
    bound: MNat.lt(U32.to_nat(len), limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.le(Nat.add(String.length(Int.text(small, prefix, mask, value)), U32.to_nat(i)), U32.to_nat(len)),
    span: Packed.Reads(Int.text(small, prefix, mask, value), t, i)) ->
    Decodes(first(small, prefix, mask, value), mask, value, Span.at(t, len, i),
      Span.at(t, len, Packed.advance(String.length(Int.text(small, prefix, mask, value)), i))):
  +s = Int.text(small, prefix, mask, value)
  read(small, prefix, mask, value, Span.at(t, len, i), Span.at(t, len, Packed.advance(String.length(s), i)), route, low,
    Span.reads(s, t, len, i, limit, bound, width, room, span))
