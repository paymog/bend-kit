import Base
import ./hpack.bend as Hp
import ./hpack-digit-proof.bend as Digit
import ./hpack-integer-wire.bend as Wire
import ./hpack-prefix-proof.bend as Prefix
import ./huffman-stream-proof.bend as Stream
import ../bits/field-proof.bend as Bits
import ../bytes/word-proof.bend as WordProof
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def octet.nat(+w: U32, +eq: {U32.and(w, 255) == w : U32}) -> MNat.lt(U32.to_nat(w), 256n):
  %eq : MNat.lt(U32.to_nat(_), 256n)
  Bits.mask_lt(w, 8)

def or.mask(+x: U32, +y: U32, +mask: U32, a: {U32.and(x, mask) == x : U32}, b: {U32.and(y, mask) == y : U32}) ->
    {U32.and(U32.or(x, y), mask) == U32.or(x, y) : U32}:
  %Equal.sym(U32, U32.and(U32.or(x, y), mask), U32.or(U32.and(x, mask), U32.and(y, mask)), Prefix.distribute(x, y, mask)) :
    {_ == U32.or(x, y) : U32}
  %Equal.sym(U32, U32.and(x, mask), x, a) : {U32.or(_, U32.and(y, mask)) == U32.or(x, y) : U32}
  %Equal.sym(U32, U32.and(y, mask), y, b) : {U32.or(x, _) == U32.or(x, y) : U32}
  {==}

def or.octet(+x: U32, +y: U32, a: {U32.is_lt(x, 256) == True{} : Bool}, b: {U32.is_lt(y, 256) == True{} : Bool}) -> MNat.lt(U32.to_nat(U32.or(x, y)), 256n):
  octet.nat(U32.or(x, y), or.mask(x, y, 255, WordProof.and255_small(x, a), WordProof.and255_small(y, b)))

def octet.small(+w: U32, h: MNat.lt(U32.to_nat(w), 256n)) -> {U32.is_lt(w, 256) == True{} : Bool}:
  %Lemmas.u32_cmp_nat_sym(w, 256) : {Cmp.is_lt(_) == True{} : Bool}
  h

def cont.tag(more: Bool) -> {U32.is_lt(Bool.pick(U32, more, 128, 0), 256) == True{} : Bool}:
  match more:
    case False{}: {==}
    case True{}: {==}

def digit(+w: U32, +more: Bool) -> MNat.lt(U32.to_nat(Digit.head(w, more)), 256n):
  or.octet(U32.and(w, 127), Bool.pick(U32, more, 128, 0),
    octet.small(U32.and(w, 127), MNat.lt_of_lt_of_le(U32.to_nat(U32.and(w, 127)), 128n, 256n, Bits.mask_lt(w, 7), {==})), cont.tag(more))

def tail(n: Nat, +w: U32, active: Bool) -> Stream.Octets(Hp.integer.tail(n, w, active)):
  match n active:
    case 0n False{}: Unit{}
    case 0n True{}: Unit{}
    case 1n+p False{}: Unit{}
    case 1n+p True{}:
      +more = U32.is_ge(w, 128)
      (digit(w, more), tail(p, U32.shrn(w, 7n), more))

def integer(small: Bool, +prefix: U32, +mask: U32, +value: U32,
    p: {U32.is_lt(prefix, 256) == True{} : Bool}, m: {U32.is_lt(mask, 256) == True{} : Bool},
    short: {U32.is_lt(value, mask) == small : Bool}) -> Stream.Octets(Wire.text(small, prefix, mask, value)):
  match small:
    case True{}:
      +v : MNat.lt(U32.to_nat(value), U32.to_nat(mask)) = (%Lemmas.u32_is_lt_nat(value, mask) : {_ == True{} : Bool}; short)
      +top : MNat.lt(U32.to_nat(mask), 256n) = (%Lemmas.u32_is_lt_nat(mask, 256) : {_ == True{} : Bool}; m)
      (or.octet(prefix, value, p, octet.small(value, MNat.lt_trans(U32.to_nat(value), U32.to_nat(mask), 256n, v, top))), Unit{})
    case False{}:
      (or.octet(prefix, mask, p, m), tail(5n, U32.sub(value, mask), True{}))
