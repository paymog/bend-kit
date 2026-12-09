import Base
import ./crc-proof.bend as CRC
import ./crc-word-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def words_append(~f: U32 -> @+w:U32 -> U32, n: Nat, +m: Nat, +t: Tree.Tree<U32>, +i: U32, +h: U32) ->
    {CRC.words(~f, Nat.add(n, m), t, i, h) == CRC.words(~f, m, t, Packed.advance(n, i), CRC.words(~f, n, t, i, h)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      words_append(~f, p, m, t, U32.add(i, 1), f(h, Tree.read(U32, t, i)))

def take_words(+n: Nat, +p: Nat, +i: Nat, +limit: Nat, h: N.lt(Nat.add(Nat.add(n, p), i), limit)) -> N.lt(Nat.add(n, i), limit):
  +ni = Nat.add(n, i)
  +npi = Nat.add(Nat.add(n, p), i)
  +le : N.le(ni, npi) = (
    %N.add_assoc_sym(n, p, i) : N.le(ni, _)
    N.add_le_add_left(i, Nat.add(p, i), n, N.le_add_left(i, p)))
  N.lt_of_le_of_lt(ni, npi, limit, le, h)

def advance_bound(+k: Nat, +i: Nat, +j: Nat, +p: Nat, +limit: Nat, e: {j == Nat.add(k, i) : Nat},
    h: N.lt(Nat.add(Nat.add(k, p), i), limit)) -> N.lt(Nat.add(p, j), limit):
  %Equal.sym(Nat, j, Nat.add(k, i), e) : N.lt(Nat.add(p, _), limit)
  %N.add_assoc(p, k, i) : N.lt(_, limit)
  %N.add_comm(k, p) : N.lt(Nat.add(_, i), limit)
  h

def advance_words(+k: U32, +i: U32, +p: Nat, +limit: Nat, hu: N.le(limit, L.pow2(32n)),
    +h: N.lt(Nat.add(Nat.add(U32.to_nat(k), p), U32.to_nat(i)), limit)) ->
    N.lt(Nat.add(p, U32.to_nat(U32.add(i, k))), limit):
  +a = U32.to_nat(k)
  +b = U32.to_nat(i)
  +hk = take_words(a, p, b, limit, h)
  +end : N.lt(Nat.add(a, b), L.pow2(32n)) = N.lt_of_lt_of_le(Nat.add(a, b), limit, L.pow2(32n), hk, hu)
  +e : {U32.to_nat(U32.add(i, k)) == Nat.add(b, a) : Nat} = L.u32_add_nat(i, k, (%N.add_comm(a, b) : N.lt(_, L.pow2(32n)); end))
  advance_bound(a, b, U32.to_nat(U32.add(i, k)), p, limit,
    (%N.add_comm(b, a) : {U32.to_nat(U32.add(i, k)) == _ : Nat}; e), h)

def lane_as_words(+h: U32, +lo: U32, +hi: U32) ->
    {Hash.crc.lane(h, Hash.W64{hi, lo}) == Hash.crc.word(Hash.crc.word(h, lo), hi) : U32}:
  +a = W.tail(h, lo)
  %Equal.sym(U32, Hash.crc.lane(h, Hash.W64{hi, lo}), W.tail(a, hi), W.lane_tail(h, lo, hi)) : {_ == Hash.crc.word(Hash.crc.word(h, lo), hi) : U32}
  %Equal.sym(U32, Hash.crc.word(h, lo), a, W.word_tail(h, lo)) : {W.tail(a, hi) == Hash.crc.word(_, hi) : U32}
  Equal.sym(U32, Hash.crc.word(a, hi), W.tail(a, hi), W.word_tail(a, hi))

def two(+t: Tree.Tree<U32>, +i: U32, +h: U32) -> {Hash.crc.lane(h, CRC.lane(t, i)) == CRC.words(~Hash.crc.word, 2n, t, i, h) : U32}:
  lane_as_words(h, Tree.read(U32, t, i), Tree.read(U32, t, U32.add(i, 1)))

def lanes(n: Nat, +t: Tree.Tree<U32>, +i: U32, +h: U32, +limit: Nat, +hu: N.le(limit, L.pow2(32n)),
    +hl: N.lt(Nat.add(Nat.mul(n, 2n), U32.to_nat(i)), limit)) ->
    {CRC.lanes(~Hash.crc.lane, n, t, i, h) == CRC.words(~Hash.crc.word, Nat.mul(n, 2n), t, i, h) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      +m = Nat.mul(p, 2n)
      +k = U32.to_nat(i)
      +a = Hash.crc.lane(h, CRC.lane(t, i))
      +b = CRC.words(~Hash.crc.word, 2n, t, i, h)
      +j = U32.add(i, 2)
      +hj = advance_words(2, i, m, limit, hu, hl)
      %Equal.sym(U32, CRC.lanes(~Hash.crc.lane, p, t, j, a), CRC.words(~Hash.crc.word, m, t, j, a), lanes(p, t, j, a, limit, hu, hj)) : {_ == CRC.words(~Hash.crc.word, Nat.mul(1n+p, 2n), t, i, h) : U32}
      %Equal.sym(U32, a, b, two(t, i, h)) : {CRC.words(~Hash.crc.word, m, t, j, _) == CRC.words(~Hash.crc.word, Nat.mul(1n+p, 2n), t, i, h) : U32}
      %Packed.advance_index(i, 2, limit, take_words(2n, m, k, limit, hl), hu) : {CRC.words(~Hash.crc.word, m, t, _, b) == CRC.words(~Hash.crc.word, Nat.mul(1n+p, 2n), t, i, h) : U32}
      Equal.sym(U32, CRC.words(~Hash.crc.word, Nat.add(2n, m), t, i, h), CRC.words(~Hash.crc.word, m, t, Packed.advance(2n, i), b), words_append(~Hash.crc.word, 2n, m, t, i, h))

def block_as_lanes(+t: Tree.Tree<U32>, +i: U32, +h: U32) ->
    {CRC.block(t, i, h) == Hash.crc.lane(Hash.crc.lane(h, CRC.lane(t, i)), CRC.lane(t, U32.add(i, 2))) : U32}:
  +a = Tree.read(U32, t, i)
  +b = Tree.read(U32, t, U32.add(i, 1))
  +j = U32.add(i, 2)
  +c = Tree.read(U32, t, j)
  +d = Tree.read(U32, t, U32.add(j, 1))
  +h1 = Hash.crc.lane(h, CRC.lane(t, i))
  +w1 = W.tail(W.tail(h, a), b)
  %Equal.sym(U32, h1, w1, W.lane_tail(h, a, b)) : {CRC.block(t, i, h) == Hash.crc.lane(_, CRC.lane(t, j)) : U32}
  %Equal.sym(U32, Hash.crc.lane(w1, CRC.lane(t, j)), W.tail(W.tail(w1, c), d), W.lane_tail(w1, c, d)) : {CRC.block(t, i, h) == _ : U32}
  W.block_tail(h, a, b, c, d)

def four(+t: Tree.Tree<U32>, +i: U32, +h: U32, +limit: Nat, +hu: N.le(limit, L.pow2(32n)), hl: N.lt(Nat.add(2n, U32.to_nat(i)), limit)) ->
    {CRC.block(t, i, h) == CRC.words(~Hash.crc.word, 4n, t, i, h) : U32}:
  +j = U32.add(i, 2)
  +a = Hash.crc.lane(h, CRC.lane(t, i))
  +b = CRC.words(~Hash.crc.word, 2n, t, i, h)
  +out = Hash.crc.lane(a, CRC.lane(t, j))
  %Equal.sym(U32, CRC.block(t, i, h), out, block_as_lanes(t, i, h)) : {_ == CRC.words(~Hash.crc.word, 4n, t, i, h) : U32}
  %Equal.sym(U32, a, b, two(t, i, h)) : {Hash.crc.lane(_, CRC.lane(t, j)) == CRC.words(~Hash.crc.word, 4n, t, i, h) : U32}
  %Equal.sym(U32, Hash.crc.lane(b, CRC.lane(t, j)), CRC.words(~Hash.crc.word, 2n, t, j, b), two(t, j, b)) : {_ == CRC.words(~Hash.crc.word, 4n, t, i, h) : U32}
  %Packed.advance_index(i, 2, limit, hl, hu) : {CRC.words(~Hash.crc.word, 2n, t, _, b) == CRC.words(~Hash.crc.word, 4n, t, i, h) : U32}
  Equal.sym(U32, CRC.words(~Hash.crc.word, 4n, t, i, h), CRC.words(~Hash.crc.word, 2n, t, Packed.advance(2n, i), b), words_append(~Hash.crc.word, 2n, 2n, t, i, h))

def blocks(n: Nat, +t: Tree.Tree<U32>, +i: U32, +h: U32, +limit: Nat, +hu: N.le(limit, L.pow2(32n)),
    +hl: N.lt(Nat.add(Nat.mul(n, 4n), U32.to_nat(i)), limit)) ->
    {CRC.blocks(n, t, i, h) == CRC.words(~Hash.crc.word, Nat.mul(n, 4n), t, i, h) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      +m = Nat.mul(p, 4n)
      +k = U32.to_nat(i)
      +a = CRC.block(t, i, h)
      +b = CRC.words(~Hash.crc.word, 4n, t, i, h)
      +j = U32.add(i, 4)
      +hj = advance_words(4, i, m, limit, hu, hl)
      +h2 = take_words(2n, 2n+m, k, limit, hl)
      %Equal.sym(U32, CRC.blocks(p, t, j, a), CRC.words(~Hash.crc.word, m, t, j, a), blocks(p, t, j, a, limit, hu, hj)) : {_ == CRC.words(~Hash.crc.word, Nat.mul(1n+p, 4n), t, i, h) : U32}
      %Equal.sym(U32, a, b, four(t, i, h, limit, hu, h2)) : {CRC.words(~Hash.crc.word, m, t, j, _) == CRC.words(~Hash.crc.word, Nat.mul(1n+p, 4n), t, i, h) : U32}
      %Packed.advance_index(i, 4, limit, take_words(4n, m, k, limit, hl), hu) : {CRC.words(~Hash.crc.word, m, t, _, b) == CRC.words(~Hash.crc.word, Nat.mul(1n+p, 4n), t, i, h) : U32}
      Equal.sym(U32, CRC.words(~Hash.crc.word, Nat.add(4n, m), t, i, h), CRC.words(~Hash.crc.word, m, t, Packed.advance(4n, i), b), words_append(~Hash.crc.word, 4n, m, t, i, h))
