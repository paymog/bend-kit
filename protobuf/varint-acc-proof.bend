import Base
import ../bits/field-proof.bend as F
import ./protobuf.bend as P
import ./tag-proof.bend as Tag
import ./varint-split-proof.bend as Split

def union(a: P.Word64, b: P.Word64) -> P.Word64:
  P.Word64{ah, al} = a
  P.Word64{bh, bl} = b
  P.Word64{U32.or(ah, bh), U32.or(al, bl)}

def shift(w: P.Word64) -> P.Word64:
  P.Word64{h, +l} = w
  P.Word64{U32.or(U32.shln(h, 7n), U32.shrn(l, 25n)), U32.shln(l, 7n)}

def bool_mix(a: Bool, b: Bool, c: Bool, +d: Bool) ->
    {Bool.or(Bool.or(a, b), Bool.or(c, d)) == Bool.or(Bool.or(a, c), Bool.or(b, d)) : Bool}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def mix_bits(+n: Nat, a: Word(n), b: Word(n), c: Word(n), d: Word(n)) ->
    {Word.or(n, Word.or(n, a, b), Word.or(n, c, d)) == Word.or(n, Word.or(n, a, c), Word.or(n, b, d)) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      match a b c d:
        case WCon{+a0, +a1} WCon{+b0, +b1} WCon{+c0, +c1} WCon{+d0, +d1}:
          +tail = Word.or(p, Word.or(p, a1, b1), Word.or(p, c1, d1))
          +end = Word.or(p, Word.or(p, a1, c1), Word.or(p, b1, d1))
          %bool_mix(a0, b0, c0, d0) : {WCon{Bool.or(Bool.or(a0, b0), Bool.or(c0, d0)), tail} == WCon{_, end} : Word(1n+p)}
          %mix_bits(p, a1, b1, c1, d1) : {WCon{Bool.or(Bool.or(a0, b0), Bool.or(c0, d0)), tail} == WCon{Bool.or(Bool.or(a0, b0), Bool.or(c0, d0)), _} : Word(1n+p)}
          {==}

def mix(a: U32, b: U32, c: U32, d: U32) -> {U32.or(U32.or(a, b), U32.or(c, d)) == U32.or(U32.or(a, c), U32.or(b, d)) : U32}:
  match a b c d:
    case U32{+al} U32{+bl} U32{+cl} U32{+dl}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Word.or(32n, al, bl), Word.or(32n, cl, dl)),
        Word.or(32n, Word.or(32n, al, cl), Word.or(32n, bl, dl)), mix_bits(32n, al, bl, cl, dl))

def or_swap(a: U32, b: U32) -> {U32.or(a, b) == U32.or(b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, x, y), Word.or(32n, y, x), F.word_or_comm(32n, x, y))

def pair_eq(+a: U32, +b: U32, +c: U32, +d: U32, e0: {a == b : U32}, e1: {c == d : U32}) -> {P.Word64{a, c} == P.Word64{b, d} : P.Word64}:
  %e0 : {P.Word64{a, c} == P.Word64{_, d} : P.Word64}
  %e1 : {P.Word64{a, c} == P.Word64{a, _} : P.Word64}
  {==}

def commute(a: P.Word64, b: P.Word64) -> {union(a, b) == union(b, a) : P.Word64}:
  P.Word64{+ah, +al} = a
  P.Word64{+bh, +bl} = b
  pair_eq(U32.or(ah, bh), U32.or(bh, ah), U32.or(al, bl), U32.or(bl, al), or_swap(ah, bh), or_swap(al, bl))

def shift_hi(+ah: U32, +bh: U32, +al: U32, +bl: U32) ->
    {U32.or(U32.shln(U32.or(ah, bh), 7n), U32.shrn(U32.or(al, bl), 25n)) ==
      U32.or(U32.or(U32.shln(ah, 7n), U32.shrn(al, 25n)), U32.or(U32.shln(bh, 7n), U32.shrn(bl, 25n))) : U32}:
  +a = U32.shln(ah, 7n)
  +b = U32.shln(bh, 7n)
  +c = U32.shrn(al, 25n)
  +d = U32.shrn(bl, 25n)
  %Equal.sym(U32, U32.shln(U32.or(ah, bh), 7n), U32.or(a, b), F.shln_or(7n, ah, bh)) :
    {U32.or(_, U32.shrn(U32.or(al, bl), 25n)) == U32.or(U32.or(a, c), U32.or(b, d)) : U32}
  %Equal.sym(U32, U32.shrn(U32.or(al, bl), 25n), U32.or(c, d), F.shrn_or(25n, al, bl)) :
    {U32.or(U32.or(a, b), _) == U32.or(U32.or(a, c), U32.or(b, d)) : U32}
  mix(a, b, c, d)

def shift_union(a: P.Word64, b: P.Word64) -> {shift(union(a, b)) == union(shift(a), shift(b)) : P.Word64}:
  P.Word64{+ah, +al} = a
  P.Word64{+bh, +bl} = b
  pair_eq(U32.or(U32.shln(U32.or(ah, bh), 7n), U32.shrn(U32.or(al, bl), 25n)),
    U32.or(U32.or(U32.shln(ah, 7n), U32.shrn(al, 25n)), U32.or(U32.shln(bh, 7n), U32.shrn(bl, 25n))),
    U32.shln(U32.or(al, bl), 7n), U32.or(U32.shln(al, 7n), U32.shln(bl, 7n)), shift_hi(ah, bh, al, bl), F.shln_or(7n, al, bl))

def join_shift(w: P.Word64, +d: U32) -> {Split.join(w, d) == union(shift(w), P.Word64{0, d}) : P.Word64}:
  P.Word64{h, +l} = w
  +hi = U32.or(U32.shln(h, 7n), U32.shrn(l, 25n))
  %Tag.or_zero(hi) : {P.Word64{_, U32.or(U32.shln(l, 7n), d)} == P.Word64{U32.or(hi, 0), U32.or(U32.shln(l, 7n), d)} : P.Word64}
  {==}

def unit_right(w: P.Word64) -> {union(w, P.Word64{0, 0}) == w : P.Word64}:
  P.Word64{+h, +l} = w
  pair_eq(U32.or(h, 0), h, U32.or(l, 0), l, Tag.or_zero(h), Tag.or_zero(l))

def unit_left(+w: P.Word64) -> {union(P.Word64{0, 0}, w) == w : P.Word64}:
  Equal.trans(P.Word64, union(P.Word64{0, 0}, w), union(w, P.Word64{0, 0}), w, commute(P.Word64{0, 0}, w), unit_right(w))

def assoc_word(+a: U32, +b: U32, +c: U32) -> {U32.or(U32.or(a, b), c) == U32.or(a, U32.or(b, c)) : U32}:
  +left : {U32.or(0, c) == c : U32} = Equal.trans(U32, U32.or(0, c), U32.or(c, 0), c, or_swap(0, c), Tag.or_zero(c))
  %left : {U32.or(U32.or(a, b), _) == U32.or(a, U32.or(b, c)) : U32}
  %Tag.or_zero(a) : {U32.or(U32.or(a, b), U32.or(0, c)) == U32.or(_, U32.or(b, c)) : U32}
  mix(a, b, 0, c)

def assoc(a: P.Word64, b: P.Word64, c: P.Word64) -> {union(union(a, b), c) == union(a, union(b, c)) : P.Word64}:
  P.Word64{+ah, +al} = a
  P.Word64{+bh, +bl} = b
  P.Word64{+ch, +cl} = c
  pair_eq(U32.or(U32.or(ah, bh), ch), U32.or(ah, U32.or(bh, ch)), U32.or(U32.or(al, bl), cl), U32.or(al, U32.or(bl, cl)),
    assoc_word(ah, bh, ch), assoc_word(al, bl, cl))
