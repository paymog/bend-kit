import Base
import ./protobuf.bend as P
import ../bytes/word-proof.bend as W
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def word_eq(+a: U32, +b: U32, h: {F.word(a) == F.word(b) : Word(32n)}) -> {a == b : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, wa, wb, h)

def or_zero(x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, a => U32{a}, Word.or(32n, w, Word.zero(32n)), w, F.word_or_zero(32n, w))

def low_fit(+x: U32, +k: U32, fit: {U32.and(x, Bits.mask(k)) == x : U32}) ->
    {F.low(32n, U32.to_nat(k), F.word(x)) == F.word(x) : Word(32n)}:
  %fit : {F.low(32n, U32.to_nat(k), F.word(x)) == F.word(_) : Word(32n)}
  Equal.cong(U32, Word(32n), F.word, U32{F.low(32n, U32.to_nat(k), F.word(x))}, U32.and(x, Bits.mask(k)),
    Equal.sym(U32, U32.and(x, Bits.mask(k)), U32{F.low(32n, U32.to_nat(k), F.word(x))}, F.and_mask_word(x, k)))

def high_part(+x: U32, +y: U32, +k: U32, +a: U32,
    sum: {Nat.add(U32.to_nat(k), U32.to_nat(a)) == 32n : Nat},
    xfits: {U32.and(x, Bits.mask(a)) == x : U32}, yfits: {U32.and(y, Bits.mask(k)) == y : U32}) ->
    {U32.shrn(U32.or(U32.shln(x, U32.to_nat(k)), y), U32.to_nat(k)) == x : U32}:
  +s = U32.to_nat(k)
  +shx = U32.shln(x, s)
  +shr_x = U32.shrn(shx, s)
  +shr_y = U32.shrn(y, s)
  %Equal.sym(U32, U32.shrn(U32.or(shx, y), s), U32.or(shr_x, shr_y), F.shrn_or(s, shx, y)) : {_ == x : U32}
  %Equal.sym(U32, shr_y, 0, F.prefix_shr_zero(y, k, F.prefix_clean(y, k, low_fit(y, k, yfits)))) : {U32.or(shr_x, _) == x : U32}
  %Equal.sym(U32, U32.or(shr_x, 0), shr_x, or_zero(shr_x)) : {_ == x : U32}
  word_eq(shr_x, x,
    (%Equal.sym(Word(32n), F.word(shr_x), F.wshr(s, 32n, F.wshl(s, 32n, F.word(x))), F.word_shr_shl(s, s, x)) : {_ == F.word(x) : Word(32n)};
    %Equal.sym(Word(32n), F.wshr(s, 32n, F.wshl(s, 32n, F.word(x))), F.low(32n, U32.to_nat(a), F.word(x)), F.shr_shl(32n, s, U32.to_nat(a), F.word(x), sum)) : {_ == F.word(x) : Word(32n)};
    low_fit(x, a, xfits)))

def low_part(+x: U32, +y: U32, +k: U32, yfits: {U32.and(y, Bits.mask(k)) == y : U32}) ->
    {U32.and(U32.or(U32.shln(x, U32.to_nat(k)), y), Bits.mask(k)) == y : U32}:
  +s = U32.to_nat(k)
  +shift = U32.shln(x, s)
  +v = U32.or(shift, y)
  %Equal.sym(U32, U32.and(v, Bits.mask(k)), U32{F.low(32n, s, F.word(v))}, F.and_mask_word(v, k)) : {_ == y : U32}
  %Equal.sym(Word(32n), F.word(v), Word.or(32n, F.word(shift), F.word(y)), F.word_or(shift, y)) : {U32{F.low(32n, s, _)} == y : U32}
  %Equal.sym(Word(32n), F.word(shift), F.wshl(s, 32n, F.word(x)), F.word_shln(s, x)) : {U32{F.low(32n, s, Word.or(32n, _, F.word(y)))} == y : U32}
  %Equal.sym(Word(32n), Word.or(32n, F.wshl(s, 32n, F.word(x)), F.word(y)), Word.or(32n, F.word(y), F.wshl(s, 32n, F.word(x))), F.word_or_comm(32n, F.wshl(s, 32n, F.word(x)), F.word(y))) : {U32{F.low(32n, s, _)} == y : U32}
  %Equal.sym(Word(32n), F.low(32n, s, Word.or(32n, F.word(y), F.wshl(s, 32n, F.word(x)))), F.low(32n, s, F.word(y)), F.low_or_shift(32n, s, s, F.word(y), F.word(x), N.le_refl(s))) : {U32{_} == y : U32}
  word_eq(U32{F.low(32n, s, F.word(y))}, y, low_fit(y, k, yfits))

def split(+n: U32, +kind: U32,
    fit: {U32.and(n, 536870911) == n : U32}, +wire: {U32.and(kind, 7) == kind : U32}) ->
    {U32.shrn(U32.or(U32.shln(n, 3n), kind), 3n) == n : U32} &
    {U32.and(U32.or(U32.shln(n, 3n), kind), 7) == kind : U32}:
  (high_part(n, kind, 3, 29, {==}, fit, wire), low_part(n, kind, 3, wire))

def not_gt(c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_gt(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: Empty.absurd({True{} == False{} : Bool}, BoolProof.false_ne_true()(h))

def tail_cmp(c: Cmp, +x: Bool, h: {Cmp.is_gt(Word.cmp.fin(x, True{}, c)) == False{} : Bool}) -> {Cmp.is_gt(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: h

def low_bound(+d: Nat, +k: Nat, w: Word(d), h: {Cmp.is_gt(Word.cmp(d, w, F.low_mask(d, k))) == False{} : Bool}) ->
    {F.low(d, k, w) == w : Word(d)}:
  match d:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+ +p:
      match k:
        case 0n:
          +w = w
          Equal.sym(Word(1n+p), w, Word.zero(1n+p), W.zero_of_ne_gt(1n+p, w, h))
        case 1n+ +q:
          match w:
            case WCon{+x, +t}:
              Equal.cong(Word(p), Word(1n+p), a => WCon{x, a}, F.low(p, q, t), t,
                low_bound(p, q, t, tail_cmp(Word.cmp(p, t, F.low_mask(p, q)), x, h)))

def cmp_mask(x: U32, +k: U32, h: {U32.is_le(x, Bits.mask(k)) == True{} : Bool}) ->
    {Cmp.is_le(Word.cmp(32n, F.word(x), F.low_mask(32n, U32.to_nat(k)))) == True{} : Bool}:
  match x:
    case U32{+w}:
      %F.mask_word(k) : {U32.is_le(U32{w}, _) == True{} : Bool}
      h

def fitted(+x: U32, +k: U32, h: {U32.is_le(x, Bits.mask(k)) == True{} : Bool}) -> {U32.and(x, Bits.mask(k)) == x : U32}:
  +w = F.word(x)
  clean : {F.low(32n, U32.to_nat(k), w) == w : Word(32n)} =
    low_bound(32n, U32.to_nat(k), w, not_gt(Word.cmp(32n, w, F.low_mask(32n, U32.to_nat(k))), cmp_mask(x, k, h)))
  %Equal.sym(U32, U32.and(x, Bits.mask(k)), U32{F.low(32n, U32.to_nat(k), w)}, F.and_mask_word(x, k)) : {_ == x : U32}
  word_eq(U32{F.low(32n, U32.to_nat(k), w)}, x, clean)

def valid_fits(+n: U32, h: {P.valid_number(n) == True{} : Bool}) -> {U32.and(n, 536870911) == n : U32}:
  fitted(n, 29, BoolProof.eq_true_of_and_right(U32.is_ge(n, 1), U32.is_le(n, 536870911), h))
