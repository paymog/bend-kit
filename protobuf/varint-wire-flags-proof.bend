import Base
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import ../bits/field-proof.bend as F
import ./protobuf.bend as P
import ./tag-proof.bend as Tag
import ./varint-encode-proof.bend as V
import ./varint-width-proof.bend as Width
import ./varint-octet-proof.bend as Octet
import ./varint-wire-write-proof.bend as W
import ./varint-wire-read-proof.bend as Read

def Positions(fuel: Nat, +i: U32, +last: U32) -> Type:
  match fuel:
    case 0n: Unit
    case 1n: Unit
    case 2n+p: {U32.is_eq(i, last) == False{} : Bool} & Positions(1n+p, U32.add(i, 1), last)

def Stops(fuel: Nat, +w: P.Word64, +max: U32) -> Type:
  match fuel:
    case 0n: Empty
    case 1n+p:
      +final = Width.iterate(p, w)
      {P.write_varint.done(final) == True{} : Bool} & {U32.is_le(Width.lo(final), max) == True{} : Bool}

def early(+i: U32, +last: U32, +max: U32, +b: U32, e: {U32.is_eq(i, last) == False{} : Bool}) -> {Read.overflow(i, last, max, b) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(i, last), False{}, e) : {Bool.and(_, U32.is_gt(b, max)) == False{} : Bool}
  {==}

def in_limit(+i: U32, +last: U32, +max: U32, +b: U32, h: {U32.is_le(b, max) == True{} : Bool}) -> {Read.overflow(i, last, max, b) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_gt(b, max), False{}, Tag.not_gt(U32.cmp(b, max), h)) : {Bool.and(U32.is_eq(i, last), _) == False{} : Bool}
  F.and_false(U32.is_eq(i, last))

def one(+i: U32, +last: U32, +max: U32, +w: P.Word64, h: Stops(1n, w, max),
    good: {U32.is_zero(Width.hi(w)) == True{} : Bool} & {U32.is_lt(Width.lo(w), 128) == True{} : Bool}) ->
    Read.Wire(1n, W.octets(1n, True{}, w), i, last, max):
  (terminate, valid) = h
  (zero, low) = good
  (in_limit(i, last, max, Width.lo(w), valid), low)

def ends_early(+fuel: Nat, +i: U32, +last: U32, +max: U32, +w: P.Word64,
    pos: Positions(2n+fuel, i, last), good: {U32.is_zero(Width.hi(w)) == True{} : Bool} & {U32.is_lt(Width.lo(w), 128) == True{} : Bool}) ->
    Read.Wire(2n+fuel, W.octets(2n+fuel, True{}, w), i, last, max):
  (posneq, tail) = pos
  (zero, low) = good
  (early(i, last, max, Width.lo(w), posneq), low)

def requires_stop(+i: U32, +last: U32, +max: U32, +w: P.Word64, h: Stops(1n, w, max), e: {P.write_varint.done(w) == False{} : Bool}) ->
    Read.Wire(1n, W.octets(1n, False{}, w), i, last, max):
  (done, fit) = h
  Empty.absurd(Read.Wire(1n, W.octets(1n, False{}, w), i, last, max), BoolProof.false_ne_true()(Equal.trans(Bool, False{}, P.write_varint.done(w), True{}, Equal.sym(Bool, P.write_varint.done(w), False{}, e), done)))

def next_shape(+fuel: Nat, +s: String, +i: U32, +last: U32, +max: U32, +b: U32,
    ok: {Read.overflow(i, last, max, b) == False{} : Bool}, more: {U32.is_lt(b, 128) == False{} : Bool},
    later: Read.Wire(1n+fuel, s, U32.add(i, 1), last, max)) ->
    Read.Wire(2n+fuel, SCon{Chr{b}, s}, i, last, max):
  match s:
    case SNil{}:
      Empty.absurd(Read.Wire(2n+fuel, SCon{Chr{b}, SNil{}}, i, last, max), later)
    case SCon{d, tail}:
      (ok, more, later)

def proof(fuel: Nat, done: Bool, +w: P.Word64, +i: U32, +last: U32, +max: U32,
    e: {P.write_varint.done(w) == done : Bool}, order: Positions(fuel, i, last), h: Stops(fuel, w, max)) ->
    Read.Wire(fuel, W.octets(fuel, done, w), i, last, max):
  match fuel done:
    case 0n _:
      h
    case 1n True{}:
      one(i, last, max, w, h, Octet.prefix(w, e))
    case 1n False{}:
      requires_stop(i, last, max, w, h, e)
    case 2n+ +p True{}:
      ends_early(p, i, last, max, w, order, Octet.prefix(w, e))
    case 2n+ +p False{}:
      (posneq, tail) = order
      +rest = P.Word64.shr7(w)
      +stop = P.write_varint.done(rest)
      +lo = Width.lo(w)
      next_shape(p, W.octets(1n+p, stop, rest), i, last, max, V.continuation(lo), early(i, last, max, V.continuation(lo), posneq), Octet.more(lo),
        proof(1n+p, stop, rest, U32.add(i, 1), last, max, {==}, tail, h))

def full32(+w: U32) -> Read.Wire(5n, W.octets(5n, P.write_varint.done(P.Word64{0, w}), P.Word64{0, w}), 0, 4, 15):
  +word : P.Word64 = P.Word64{0, w}
  proof(5n, P.write_varint.done(word), word, 0, 4, 15, {==}, ({==}, {==}, {==}, {==}, Unit{}), Width.final32(w))

def full64(+w: P.Word64) -> Read.Wire(10n, W.octets(10n, P.write_varint.done(w), w), 0, 9, 1):
  proof(10n, P.write_varint.done(w), w, 0, 9, 1, {==}, ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}), Width.final64(w))
