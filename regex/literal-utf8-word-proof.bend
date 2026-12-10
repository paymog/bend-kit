import Base
import ../bits/field-proof.bend as W
import ../encoding/utf8-arithmetic-proof.bend as A
import ../encoding/utf8-spec.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def first(+d: Nat, w: Word(1n+d)) -> Bool:
  WCon{h, _} = w
  h

def rest(+d: Nat, w: Word(1n+d)) -> Word(d):
  WCon{_, t} = w
  t

def low.add(+d: Nat, k: Nat, +a: Word(d), +b: Word(d), clean: {W.low(d, k, a) == Word.zero(d) : Word(d)}) ->
    {Word.or(d, a, W.low(d, k, b)) == Word.adc(d, a, W.low(d, k, b), False{}, False{}) : Word(d)}:
  match d k:
    case 0n _:
      {==}
    case 1n+ +p 0n:
      Equal.trans(Word(1n+p), Word.or(1n+p, a, Word.zero(1n+p)), a, Word.adc(1n+p, a, Word.zero(1n+p), False{}, False{}),
        W.word_or_zero(1n+p, a), Equal.sym(Word(1n+p), Word.adc(1n+p, a, Word.zero(1n+p), False{}, False{}), a, L.adc_zero(1n+p, a, False{})))
    case 1n+ +p 1n+ +q:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, Word.or(p, at, W.low(p, q, bt)),
            Word.adc(p, at, W.low(p, q, bt), False{}, False{}),
            low.add(p, q, at, bt, Equal.cong(Word(1n+p), Word(p), rest(p), WCon{False{}, W.low(p, q, at)}, Word.zero(1n+p), clean)))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), t => WCon{True{}, t}, Word.or(p, at, W.low(p, q, bt)),
            Word.adc(p, at, W.low(p, q, bt), False{}, False{}),
            low.add(p, q, at, bt, Equal.cong(Word(1n+p), Word(p), rest(p), WCon{False{}, W.low(p, q, at)}, Word.zero(1n+p), clean)))
        case WCon{True{}, +at} WCon{+h, +bt}:
          +a1 : Word(1n+p) = WCon{True{}, at}
          +b1 = W.low(1n+p, 1n+q, WCon{h, bt})
          Empty.absurd({Word.or(1n+p, a1, b1) == Word.adc(1n+p, a1, b1, False{}, False{}) : Word(1n+p)},
            B.true_ne_false()(Equal.cong(Word(1n+p), Bool, first(p), WCon{True{}, W.low(p, q, at)}, Word.zero(1n+p), clean)))

def low.tag(+k: Nat, tag: U32, x: U32, clean: {W.low(32n, k, W.word(tag)) == Word.zero(32n) : Word(32n)}) ->
    {U32.or(tag, U32{W.low(32n, k, W.word(x))}) == U32.add(tag, U32{W.low(32n, k, W.word(x))}) : U32}:
  U32{+w} = tag
  U32{+v} = x
  +lo = W.low(32n, k, v)
  Equal.cong(Word(32n), U32, out => U32{out}, Word.or(32n, w, lo), Word.adc(32n, w, lo, False{}, False{}), low.add(32n, k, w, v, clean))

def low.keep(+n: Nat, +k: Nat, +w: Word(n), h: N.lt(Word.to_nat(n, w), L.pow2(k))) -> {W.low(n, k, w) == w : Word(n)}:
  L.word_to_nat_inj(n, W.low(n, k, w), w,
    Equal.trans(Nat, Word.to_nat(n, W.low(n, k, w)), Nat.mod(Word.to_nat(n, w), L.pow2(k)), Word.to_nat(n, w),
      W.low_mod(n, k, w), N.mod_eq_of_lt(Word.to_nat(n, w), L.pow2(k), h)))

def tag(+k: Nat, +a: U32, x: U32, clean: {W.low(32n, k, W.word(a)) == Word.zero(32n) : Word(32n)},
    fit: N.lt(U32.to_nat(x), L.pow2(k))) -> {U32.or(a, x) == U32.add(a, x) : U32}:
  U32{+w} = x
  %low.keep(32n, k, w, fit) : {U32.or(a, U32{_}) == U32.add(a, U32{_}) : U32}
  low.tag(k, a, U32{w}, clean)

def digit(+c: U32, +k: Nat) -> {(128 .|. ((c >> k) .&. 63) : U32) == S.digit(c, k) : U32}:
  +x = (c >> k : U32)
  +m = U32.and(x, 63)
  +lo : U32 = U32{W.low(32n, 6n, W.word(x))}
  %Equal.sym(U32, m, lo, W.and_mask_word(x, 6)) : {U32.or(128, _) == U32.add(128, _) : U32}
  low.tag(6n, 128, x, {==})

def lead.two(+c: U32, small: {U32.is_lt(c, 2048) == True{} : Bool}) ->
    {(192 .|. (c >> 6n) : U32) == (192 + (c >> 6n) : U32) : U32}:
  +x = (c >> 6n : U32)
  +h = A.lt.prev(c, 2048, 2047, {==}, {==}, small)
  +lo = A.le.nat(x, 31, A.shift6.le(c, 2047, h))
  tag(6n, 192, x, {==}, N.lt_succ_of_le(U32.to_nat(x), 63n, N.le_trans(U32.to_nat(x), 31n, 63n, lo, {==})))

def lead.three(+c: U32, small: {U32.is_lt(c, 65536) == True{} : Bool}) ->
    {(224 .|. (c >> 12n) : U32) == (224 + (c >> 12n) : U32) : U32}:
  +x = (c >> 12n : U32)
  +h = A.lt.prev(c, 65536, 65535, {==}, {==}, small)
  +lo = A.le.nat(x, 15, A.shift12.le(c, 65535, h))
  tag(5n, 224, x, {==}, N.lt_succ_of_le(U32.to_nat(x), 31n, N.le_trans(U32.to_nat(x), 15n, 31n, lo, {==})))

def lead.four(+c: U32, scalar: {U32.is_le(c, 1114111) == True{} : Bool}) ->
    {(240 .|. (c >> 18n) : U32) == (240 + (c >> 18n) : U32) : U32}:
  +x = (c >> 18n : U32)
  +lo = A.le.nat(x, 4, A.shift18.le(c, 1114111, scalar))
  tag(4n, 240, x, {==}, N.lt_succ_of_le(U32.to_nat(x), 15n, N.le_trans(U32.to_nat(x), 4n, 15n, lo, {==})))
