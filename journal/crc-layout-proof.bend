import Base
import ./crc-proof.bend as CRC
import ./crc-traversal-proof.bend as Walk
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import ../bits/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def split(+v: U32, +k: U32) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(v, U32.to_nat(k))), L.pow2(U32.to_nat(k))), U32.to_nat(U32.and(v, Bits.mask(k)))) == U32.to_nat(v) : Nat}:
  +n = U32.to_nat(k)
  +w = Field.word(v)
  %Equal.sym(Nat, U32.to_nat(U32.shrn(v, n)), Field.high(32n, n, w), Field.shrn_high(n, v)) :
    {Nat.add(Nat.mul(_, L.pow2(n)), U32.to_nat(U32.and(v, Bits.mask(k)))) == U32.to_nat(v) : Nat}
  %Equal.sym(U32, U32.and(v, Bits.mask(k)), U32{Field.low(32n, n, w)}, Field.and_mask_word(v, k)) :
    {Nat.add(Nat.mul(Field.high(32n, n, w), L.pow2(n)), U32.to_nat(_)) == U32.to_nat(v) : Nat}
  %Field.word_nat(v) : {Nat.add(Nat.mul(Field.high(32n, n, w), L.pow2(n)), Word.to_nat(32n, Field.low(32n, n, w))) == _ : Nat}
  Field.low_high(32n, n, w)

def twice_sum(a: Nat, +b: Nat) -> {Nat.mul(Nat.add(a, b), 2n) == Nat.add(Nat.mul(a, 2n), Nat.mul(b, 2n)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, n => 2n+n, Nat.mul(Nat.add(p, b), 2n), Nat.add(Nat.mul(p, 2n), Nat.mul(b, 2n)), twice_sum(p, b))

def twice_twice(a: Nat) -> {Nat.mul(Nat.mul(a, 2n), 2n) == Nat.mul(a, 4n) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, n => 4n+n, Nat.mul(Nat.mul(p, 2n), 2n), Nat.mul(p, 4n), twice_twice(p))

def q(+len: U32) -> U32:
  U32.shrn(len, 2n)

def b(+len: U32) -> Nat:
  U32.to_nat(U32.shrn(len, 4n))

def l(+len: U32) -> Nat:
  U32.to_nat(U32.and(U32.shrn(len, 3n), 1))

def w(+len: U32) -> Nat:
  U32.to_nat(U32.and(q(len), 1))

def rem(+len: U32) -> Nat:
  U32.to_nat(U32.and(len, 3))

def block_words(+len: U32) -> Nat:
  Nat.mul(b(len), 4n)

def lane_words(+len: U32) -> Nat:
  Nat.mul(l(len), 2n)

def before_word(+len: U32) -> Nat:
  Nat.add(block_words(len), lane_words(len))

def before_word_eq(+len: U32) -> {before_word(len) == Nat.mul(U32.to_nat(U32.shrn(len, 3n)), 2n) : Nat}:
  +x = U32.shrn(len, 3n)
  %split(x, 1) : {before_word(len) == Nat.mul(_, 2n) : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.add(Nat.mul(b(len), 2n), l(len)), 2n), Nat.add(Nat.mul(Nat.mul(b(len), 2n), 2n), lane_words(len)), twice_sum(Nat.mul(b(len), 2n), l(len))) : {before_word(len) == _ : Nat}
  %twice_twice(b(len)) : {Nat.add(_, lane_words(len)) == Nat.add(Nat.mul(Nat.mul(b(len), 2n), 2n), lane_words(len)) : Nat}
  {==}

def word_count(+len: U32) -> {Nat.add(before_word(len), w(len)) == U32.to_nat(q(len)) : Nat}:
  %Equal.sym(Nat, before_word(len), Nat.mul(U32.to_nat(U32.shrn(len, 3n)), 2n), before_word_eq(len)) : {Nat.add(_, w(len)) == U32.to_nat(q(len)) : Nat}
  split(q(len), 1)

def byte_count(+len: U32) -> {Nat.add(Nat.mul(U32.to_nat(q(len)), 4n), rem(len)) == U32.to_nat(len) : Nat}:
  split(len, 2)

def bound_left(+a: Nat, +b: Nat, +n: Nat, +limit: Nat, e: {Nat.add(a, b) == n : Nat}, h: N.lt(n, limit)) -> N.lt(a, limit):
  N.lt_of_le_of_lt(a, Nat.add(a, b), limit, N.le_add_right(a, b),
    (%Equal.sym(Nat, Nat.add(a, b), n, e) : N.lt(_, limit); h))

def first_bound(+len: U32) -> N.lt(block_words(len), L.pow2(32n)):
  bound_left(block_words(len), Nat.add(lane_words(len), w(len)), U32.to_nat(q(len)), L.pow2(32n), (
    %Equal.sym(Nat, Nat.add(block_words(len), Nat.add(lane_words(len), w(len))), Nat.add(before_word(len), w(len)), N.add_assoc_sym(block_words(len), lane_words(len), w(len))) : {_ == U32.to_nat(q(len)) : Nat}
    word_count(len)), L.u32_to_nat_lt(q(len)))

def second_bound(+len: U32) -> N.lt(before_word(len), L.pow2(32n)):
  bound_left(before_word(len), w(len), U32.to_nat(q(len)), L.pow2(32n), word_count(len), L.u32_to_nat_lt(q(len)))

def first(+len: U32) -> U32:
  U32.shln(U32.shrn(len, 4n), 2n)

def second(+len: U32) -> U32:
  U32.shln(U32.shrn(len, 3n), 1n)

# Keep the 32-bit modulus folded during conversion (bendlang/bend#1071).
def shln_factor(+v: U32, +k: Nat, +factor: Nat, +e: {L.pow2(k) == factor : Nat}, +power: Nat,
    ep: {L.pow2(32n) == power : Nat}, h: N.lt(Nat.mul(U32.to_nat(v), factor), power)) ->
    {U32.to_nat(U32.shln(v, k)) == Nat.mul(U32.to_nat(v), factor) : Nat}:
  %e : {U32.to_nat(U32.shln(v, k)) == Nat.mul(U32.to_nat(v), _) : Nat}
  Field.shln_nat(v, k, (
    %Equal.sym(Nat, L.pow2(k), factor, e) : N.lt(Nat.mul(U32.to_nat(v), _), L.pow2(32n))
    %Equal.sym(Nat, L.pow2(32n), power, ep) : N.lt(Nat.mul(U32.to_nat(v), factor), _)
    h))

def first_eq_at(+len: U32, +power: Nat, ep: {L.pow2(32n) == power : Nat}, h: N.lt(block_words(len), power)) ->
    {U32.to_nat(first(len)) == block_words(len) : Nat}:
  shln_factor(U32.shrn(len, 4n), 2n, 4n, {==}, power, ep, h)

def first_eq(+len: U32) -> {U32.to_nat(first(len)) == block_words(len) : Nat}:
  first_eq_at(len, L.pow2(32n), {==}, first_bound(len))

def second_eq_at(+len: U32, +power: Nat, ep: {L.pow2(32n) == power : Nat}, h: N.lt(before_word(len), power)) ->
    {U32.to_nat(second(len)) == before_word(len) : Nat}:
  +half = U32.shrn(len, 3n)
  +m = Nat.mul(U32.to_nat(half), 2n)
  %Equal.sym(Nat, before_word(len), m, before_word_eq(len)) : {U32.to_nat(second(len)) == _ : Nat}
  shln_factor(half, 1n, 2n, {==}, power, ep, (%before_word_eq(len) : N.lt(_, power); h))

def second_eq(+len: U32) -> {U32.to_nat(second(len)) == before_word(len) : Nat}:
  second_eq_at(len, L.pow2(32n), {==}, second_bound(len))

def chunk_start(+i: U32, +j: U32, +n: Nat, +limit: Nat, hu: N.le(limit, L.pow2(32n)), h: N.lt(Nat.add(n, U32.to_nat(i)), limit),
    e: {U32.to_nat(j) == Nat.add(n, U32.to_nat(i)) : Nat}) -> {j == Packed.advance(n, i) : U32}:
  Packed.advance_equal(j, i, n, limit, e, h, hu)

def lane_start(+len: U32, +limit: Nat, hu: N.le(limit, L.pow2(32n)), +h: N.lt(block_words(len), limit)) -> {first(len) == Packed.advance(block_words(len), 0) : U32}:
  +n = block_words(len)
  +e0 = Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n))
  chunk_start(0, first(len), n, limit, hu, (%e0 : N.lt(_, limit); h), (%e0 : {U32.to_nat(first(len)) == _ : Nat}; first_eq(len)))

def word_start(+len: U32, +limit: Nat, hu: N.le(limit, L.pow2(32n)), +h: N.lt(before_word(len), limit)) ->
    {second(len) == Packed.advance(lane_words(len), first(len)) : U32}:
  +a = block_words(len)
  +b = lane_words(len)
  +e = Equal.sym(Nat, U32.to_nat(first(len)), a, first_eq(len))
  +c = N.add_comm(a, b)
  chunk_start(first(len), second(len), b, limit, hu,
    (%e : N.lt(Nat.add(b, _), limit); %c : N.lt(_, limit); h),
    (%e : {U32.to_nat(second(len)) == Nat.add(b, _) : Nat}; %c : {U32.to_nat(second(len)) == _ : Nat}; second_eq(len)))

def early(+a: Nat, +b: Nat, +limit: Nat, h: N.lt(Nat.add(a, b), limit)) -> N.lt(a, limit):
  N.lt_of_le_of_lt(a, Nat.add(a, b), limit, N.le_add_right(a, b), h)

def initial_long(+len: U32, +t: Tree.Tree<U32>, +h: U32, +limit: Nat, +hu: N.le(limit, L.pow2(32n)), hf: N.lt(U32.to_nat(q(len)), limit)) ->
    {CRC.initial(False{}, len, t, h) == CRC.words(~Hash.crc.word, U32.to_nat(q(len)), t, 0, h) : U32}:
  +a = block_words(len)
  +u = lane_words(len)
  +m = before_word(len)
  +n = w(len)
  +i = first(len)
  +j = second(len)
  +x = CRC.blocks(b(len), t, 0, h)
  +y = CRC.lanes(~Hash.crc.lane, l(len), t, i, x)
  +wx = CRC.words(~Hash.crc.word, a, t, 0, h)
  +wy = CRC.words(~Hash.crc.word, u, t, i, wx)
  +wz = CRC.words(~Hash.crc.word, m, t, 0, h)
  +hl = early(m, n, limit, (%Equal.sym(Nat, Nat.add(m, n), U32.to_nat(q(len)), word_count(len)) : N.lt(_, limit); hf))
  +ha = early(a, u, limit, hl)
  +e1 = lane_start(len, limit, hu, ha)
  +e2 : {j == Packed.advance(m, 0) : U32} = (
    %Equal.sym(U32, Packed.advance(m, 0), Packed.advance(u, Packed.advance(a, 0)), Packed.advance_add(a, u, 0)) : {j == _ : U32}
    %e1 : {j == Packed.advance(u, _) : U32}
    word_start(len, limit, hu, hl))
  +bl = Walk.blocks(b(len), t, 0, h, limit, hu, (%Equal.sym(Nat, Nat.add(a, 0n), a, N.add_zero(a)) : N.lt(_, limit); ha))
  +lc = Walk.lanes(l(len), t, i, wx, limit, hu, (%Equal.sym(Nat, U32.to_nat(i), a, first_eq(len)) : N.lt(Nat.add(u, _), limit); %N.add_comm(a, u) : N.lt(_, limit); hl))
  %Equal.sym(U32, x, wx, bl) : {CRC.words(~Hash.crc.word, n, t, j, CRC.lanes(~Hash.crc.lane, l(len), t, i, _)) == CRC.words(~Hash.crc.word, U32.to_nat(q(len)), t, 0, h) : U32}
  %Equal.sym(U32, CRC.lanes(~Hash.crc.lane, l(len), t, i, wx), wy, lc) : {CRC.words(~Hash.crc.word, n, t, j, _) == CRC.words(~Hash.crc.word, U32.to_nat(q(len)), t, 0, h) : U32}
  %Equal.sym(U32, i, Packed.advance(a, 0), e1) : {CRC.words(~Hash.crc.word, n, t, j, CRC.words(~Hash.crc.word, u, t, _, wx)) == CRC.words(~Hash.crc.word, U32.to_nat(q(len)), t, 0, h) : U32}
  %Walk.words_append(~Hash.crc.word, a, u, t, 0, h) : {CRC.words(~Hash.crc.word, n, t, j, _) == CRC.words(~Hash.crc.word, U32.to_nat(q(len)), t, 0, h) : U32}
  %Equal.sym(U32, j, Packed.advance(m, 0), e2) : {CRC.words(~Hash.crc.word, n, t, _, wz) == CRC.words(~Hash.crc.word, U32.to_nat(q(len)), t, 0, h) : U32}
  %Walk.words_append(~Hash.crc.word, m, n, t, 0, h) : {_ == CRC.words(~Hash.crc.word, U32.to_nat(q(len)), t, 0, h) : U32}
  %word_count(len) : {CRC.words(~Hash.crc.word, Nat.add(m, n), t, 0, h) == CRC.words(~Hash.crc.word, _, t, 0, h) : U32}
  {==}

def initial(short: Bool, +len: U32, +t: Tree.Tree<U32>, +h: U32) ->
    {CRC.initial(short, len, t, h) == CRC.words(~Hash.crc.word, U32.to_nat(q(len)), t, 0, h) : U32}:
  match short:
    case True{}:
      {==}
    case False{}:
      +qn = U32.to_nat(q(len))
      initial_long(len, t, h, 1n+qn, N.succ_le_of_lt(qn, L.pow2(32n), L.u32_to_nat_lt(q(len))), N.lt_succ_self(qn))
