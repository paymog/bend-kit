import Base
import bend-kit-hash@0.3.2.4/hash.bend as H
import ./crc-reference.bend as Ref
import ./crc-linear-proof.bend as Lin
import ./crc-word-proof.bend as WordP

def block_word(+crc: U32, +w: U32) -> U32:
  WordP.run(32n, U32.xor(crc, w))

def distributive(+n: Nat, +a: U32, +b: U32) ->
    {WordP.run(n, U32.xor(a, b)) == U32.xor(WordP.run(n, a), WordP.run(n, b)) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, t => U32{t}, Ref.advance(n, Word.xor(32n, x, y)), Word.xor(32n, Ref.advance(n, x), Ref.advance(n, y)), Lin.advance_xor(n, x, y))

def later(+n: Nat, +m: Nat, +a: U32) -> {WordP.run(Nat.add(n, m), a) == WordP.run(m, WordP.run(n, a)) : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, t => U32{t}, Ref.advance(Nat.add(n, m), w), Ref.advance(m, Ref.advance(n, w)), Lin.advance_add(n, m, w))

def step(+crc: U32, +w: U32) -> {block_word(crc, w) == H.crc.word(crc, w) : U32}:
  WordP.at0(U32.xor(crc, w))

def two(+a: U32, +b: U32) -> U32:
  block_word(WordP.run(32n, a), b)

def next_two(+a: U32, +b: U32) -> {two(a, b) == U32.xor(WordP.run(64n, a), WordP.run(32n, b)) : U32}:
  +n = WordP.run(32n, a)
  %later(32n, 32n, a) : {two(a, b) == U32.xor(_, WordP.run(32n, b)) : U32}
  distributive(32n, n, b)

def lane(+crc: U32, +m: H.W64) -> {block_word(block_word(crc, H.W64.lo(m)), H.W64.hi(m)) == H.crc.lane(crc, m) : U32}:
  match m:
    case H.W64{+hi, +lo}:
      +a = U32.xor(crc, lo)
      +p = WordP.packed(~H.crc.tab7, ~H.crc.tab6, ~H.crc.tab5, ~H.crc.tab4, a)
      +q = WordP.packed(~H.crc.tab3, ~H.crc.tab2, ~H.crc.tab1, ~H.crc.tab, hi)
      %WordP.at32(a) : {two(a, hi) == U32.xor(_, q) : U32}
      %WordP.at0(hi) : {two(a, hi) == U32.xor(WordP.run(64n, a), _) : U32}
      next_two(a, hi)

def even(+a: U32, +b: U32, +c: U32, +d: U32) -> U32:
  block_word(block_word(two(a, b), c), d)

def pairs(+a: U32, +b: U32, +c: U32, +d: U32) ->
    {even(a, b, c, d) == U32.xor(U32.xor(WordP.run(128n, a), WordP.run(96n, b)), U32.xor(WordP.run(64n, c), WordP.run(32n, d))) : U32}:
  +x = two(a, b)
  +y = U32.xor(x, c)
  +z = U32.xor(WordP.run(128n, a), WordP.run(96n, b))
  +v = WordP.run(64n, c)
  +w = WordP.run(32n, d)
  %Equal.sym(U32, two(y, d), U32.xor(WordP.run(64n, y), w), next_two(y, d)) : {_ == U32.xor(z, U32.xor(v, w)) : U32}
  %Equal.sym(U32, WordP.run(64n, y), U32.xor(WordP.run(64n, x), v), distributive(64n, x, c)) : {U32.xor(_, w) == U32.xor(z, U32.xor(v, w)) : U32}
  %Equal.sym(U32, x, U32.xor(WordP.run(64n, a), WordP.run(32n, b)), next_two(a, b)) : {U32.xor(U32.xor(WordP.run(64n, _), v), w) == U32.xor(z, U32.xor(v, w)) : U32}
  %Equal.sym(U32, WordP.run(64n, U32.xor(WordP.run(64n, a), WordP.run(32n, b))), U32.xor(WordP.run(64n, WordP.run(64n, a)), WordP.run(64n, WordP.run(32n, b))), distributive(64n, WordP.run(64n, a), WordP.run(32n, b))) :
    {U32.xor(U32.xor(_, v), w) == U32.xor(z, U32.xor(v, w)) : U32}
  %later(64n, 64n, a) : {U32.xor(U32.xor(U32.xor(_, WordP.run(64n, WordP.run(32n, b))), v), w) == U32.xor(z, U32.xor(v, w)) : U32}
  %later(32n, 64n, b) : {U32.xor(U32.xor(U32.xor(WordP.run(128n, a), _), v), w) == U32.xor(z, U32.xor(v, w)) : U32}
  WordP.xor_assoc(z, v, w)

def block(+crc: U32, +m: H.W64, +v: H.W64) ->
    {block_word(block_word(block_word(block_word(crc, H.W64.lo(m)), H.W64.hi(m)), H.W64.lo(v)), H.W64.hi(v)) == H.crc.block(crc, m, v) : U32}:
  match m v:
    case H.W64{+hi, +lo} H.W64{+nh, +nl}:
      +a = U32.xor(crc, lo)
      +p = WordP.packed(~(+i => H.crc.tab15(i)), ~(+i => H.crc.tab14(i)), ~(+i => H.crc.tab13(i)), ~(+i => H.crc.tab12(i)), a)
      +q = WordP.packed(~(+i => H.crc.tab11(i)), ~(+i => H.crc.tab10(i)), ~(+i => H.crc.tab9(i)), ~(+i => H.crc.tab8(i)), hi)
      +r = WordP.packed(~H.crc.tab7, ~H.crc.tab6, ~H.crc.tab5, ~H.crc.tab4, nl)
      +s = WordP.packed(~H.crc.tab3, ~H.crc.tab2, ~H.crc.tab1, ~H.crc.tab, nh)
      +result = even(a, hi, nl, nh)
      %WordP.at96(a) : {result == U32.xor(U32.xor(_, q), U32.xor(r, s)) : U32}
      %WordP.at64(hi) : {result == U32.xor(U32.xor(WordP.run(128n, a), _), U32.xor(r, s)) : U32}
      %WordP.at32(nl) : {result == U32.xor(U32.xor(WordP.run(128n, a), WordP.run(96n, hi)), U32.xor(_, s)) : U32}
      %WordP.at0(nh) : {result == U32.xor(U32.xor(WordP.run(128n, a), WordP.run(96n, hi)), U32.xor(WordP.run(64n, nl), _)) : U32}
      pairs(a, hi, nl, nh)
