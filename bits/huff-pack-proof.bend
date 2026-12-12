import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-assign-proof.bend as A

def low_is(+w: U32, +n: U32, hn: N.le(U32.to_nat(n), 32n), h: N.lt(U32.to_nat(w), L.pow2(U32.to_nat(n)))) ->
    {U32{F.low(32n, U32.to_nat(n), F.word(w))} == w : U32}:
  Equal.trans(U32, U32{F.low(32n, U32.to_nat(n), F.word(w))}, U32.and(w, B.mask(n)), w,
    Equal.sym(U32, U32.and(w, B.mask(n)), U32{F.low(32n, U32.to_nat(n), F.word(w))}, F.and_mask_word(w, n)), F.and_mask_small(w, n, hn, h))

def clean_low(+w: U32, +n: U32, hn: N.le(U32.to_nat(n), 32n), h: N.lt(U32.to_nat(w), L.pow2(U32.to_nat(n)))) ->
    {F.low(32n, U32.to_nat(n), F.word(w)) == F.word(w) : Word(32n)}:
  Equal.cong(U32, Word(32n), F.word, U32{F.low(32n, U32.to_nat(n), F.word(w))}, w, low_is(w, n, hn, h))

def high_zero(+len: U32, h: N.lt(U32.to_nat(len), 32n)) -> {U32.shrn(len, 5n) == 0 : U32}:
  F.prefix_shr_zero(len, 5, F.prefix_clean(len, 5, clean_low(len, 5, {==}, h)))

def symbol_from(+sym: U32, +len: U32, hs: {U32{F.low(32n, 27n, F.word(sym))} == sym : U32}, hl: N.lt(U32.to_nat(len), 32n)) ->
    {U32.shrn(A.pack(sym, len), 5n) == sym : U32}:
  +x = U32.shln(sym, 5n)
  %Equal.sym(U32, U32.shrn(U32.or(x, len), 5n), U32.or(U32.shrn(x, 5n), U32.shrn(len, 5n)), F.shrn_or(5n, x, len)) : {_ == sym : U32}
  %Equal.sym(U32, U32.shrn(len, 5n), 0, high_zero(len, hl)) : {U32.or(U32.shrn(x, 5n), _) == sym : U32}
  %Equal.sym(U32, U32.shrn(x, 5n), U32{F.low(32n, 27n, F.word(sym))}, F.u32_shr_shl(5n, 27n, sym, {==})) : {U32.or(_, 0) == sym : U32}
  %Equal.sym(U32, U32{F.low(32n, 27n, F.word(sym))}, sym, hs) : {U32.or(_, 0) == sym : U32}
  %Equal.sym(U32, U32.or(sym, 0), U32.or(0, sym), F.u32_or_comm(sym, 0)) : {_ == sym : U32}
  F.u32_zero_or(sym)

def symbol(+sym: U32, +len: U32, hs: {U32.and(sym, B.mask(27)) == sym : U32}, hl: N.lt(U32.to_nat(len), 32n)) ->
    {U32.shrn(A.pack(sym, len), 5n) == sym : U32}:
  symbol_from(sym, len, Equal.trans(U32, U32{F.low(32n, 27n, F.word(sym))}, U32.and(sym, B.mask(27)), sym,
    Equal.sym(U32, U32.and(sym, B.mask(27)), U32{F.low(32n, 27n, F.word(sym))}, F.and_mask_word(sym, 27)), hs), hl)

def low_shift(+sym: U32) -> {F.low(32n, 5n, F.word(U32.shln(sym, 5n))) == Word.zero(32n) : Word(32n)}:
  %Equal.sym(U32, U32.shln(sym, 5n), U32{F.wshl(5n, 32n, F.word(sym))}, F.shln_word(5n, sym)) :
    {F.low(32n, 5n, F.word(_)) == Word.zero(32n) : Word(32n)}
  F.low_shift_zero(32n, 5n, F.word(sym))

def length_word(+w: Word(32n), +v: Word(32n), left: {F.low(32n, 5n, w) == Word.zero(32n) : Word(32n)}, right: {F.low(32n, 5n, v) == v : Word(32n)}) ->
    {F.low(32n, 5n, Word.or(32n, w, v)) == v : Word(32n)}:
  %Equal.sym(Word(32n), F.low(32n, 5n, Word.or(32n, w, v)), Word.or(32n, F.low(32n, 5n, w), F.low(32n, 5n, v)), F.low_or(32n, 5n, w, v)) : {_ == v : Word(32n)}
  %Equal.sym(Word(32n), F.low(32n, 5n, w), Word.zero(32n), left) : {Word.or(32n, _, F.low(32n, 5n, v)) == v : Word(32n)}
  %Equal.sym(Word(32n), F.low(32n, 5n, v), v, right) : {Word.or(32n, Word.zero(32n), _) == v : Word(32n)}
  %Equal.sym(Word(32n), Word.or(32n, Word.zero(32n), v), Word.or(32n, v, Word.zero(32n)), F.word_or_comm(32n, Word.zero(32n), v)) : {_ == v : Word(32n)}
  F.word_or_zero(32n, v)

def length_or(a: U32, b: U32, za: {F.low(32n, 5n, F.word(a)) == Word.zero(32n) : Word(32n)}, hb: {F.low(32n, 5n, F.word(b)) == F.word(b) : Word(32n)}) ->
    {U32.and(U32.or(a, b), 31) == b : U32}:
  match a b:
    case U32{+w} U32{+v}:
      %Equal.sym(U32, U32.and(U32.or(U32{w}, U32{v}), B.mask(5)), U32{F.low(32n, 5n, Word.or(32n, w, v))}, F.and_mask_word(U32.or(U32{w}, U32{v}), 5)) :
        {_ == U32{v} : U32}
      Equal.cong(Word(32n), U32, x => U32{x}, F.low(32n, 5n, Word.or(32n, w, v)), v, length_word(w, v, za, hb))

def length(+sym: U32, +len: U32, h: N.lt(U32.to_nat(len), 32n)) -> {U32.and(A.pack(sym, len), 31) == len : U32}:
  length_or(U32.shln(sym, 5n), len, low_shift(sym), clean_low(len, 5, {==}, h))
