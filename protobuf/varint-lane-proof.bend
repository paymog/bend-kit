import Base
import ../bits/field-proof.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N
import ./protobuf.bend as P
import ./tag-proof.bend as T
import ./varint-acc-proof.bend as A
import ./varint-split-proof.bend as S
import ./varint-width-proof.bend as Width

def zero_left(+x: U32) -> {U32.or(0, x) == x : U32}:
  Equal.trans(U32, U32.or(0, x), U32.or(x, 0), x, A.or_swap(0, x), T.or_zero(x))

def insert_low(cross: Bool, +i: U32, +d: U32, +h: U32, +l: U32) ->
    {P.varint.add.low(cross, i, d, h, l) == A.union(P.Word64{h, l}, P.varint.add.low(cross, i, d, 0, 0)) : P.Word64}:
  match cross:
    case False{}:
      +part = U32.shln(d, U32.to_nat(U32.mul(i, 7)))
      %T.or_zero(h) : {P.Word64{_, U32.or(l, part)} == P.Word64{U32.or(h, 0), U32.or(l, U32.or(0, part))} : P.Word64}
      %Equal.sym(U32, U32.or(0, part), part, zero_left(part)) : {P.Word64{U32.or(h, 0), U32.or(l, part)} == P.Word64{U32.or(h, 0), U32.or(l, _)} : P.Word64}
      {==}
    case True{}:
      +high = U32.shrn(d, 4n)
      +low = U32.shln(d, 28n)
      %Equal.sym(U32, U32.or(0, high), high, zero_left(high)) : {P.Word64{U32.or(h, high), U32.or(l, low)} == P.Word64{U32.or(h, _), U32.or(l, U32.or(0, low))} : P.Word64}
      %Equal.sym(U32, U32.or(0, low), low, zero_left(low)) : {P.Word64{U32.or(h, high), U32.or(l, low)} == P.Word64{U32.or(h, high), U32.or(l, _)} : P.Word64}
      {==}

def insert(first: Bool, +i: U32, +d: U32, w: P.Word64) ->
    {P.varint.add.pick(first, i, d, w) == A.union(w, P.varint.add.pick(first, i, d, P.Word64{0, 0})) : P.Word64}:
  match first w:
    case True{} P.Word64{h, l}:
      insert_low(U32.is_eq(i, 4), i, d, h, l)
    case False{} P.Word64{+h, +l}:
      +part = U32.shln(d, U32.to_nat(U32.sub(U32.mul(i, 7), 32)))
      %T.or_zero(l) : {P.Word64{U32.or(h, part), _} == P.Word64{U32.or(h, U32.or(0, part)), U32.or(l, 0)} : P.Word64}
      %Equal.sym(U32, U32.or(0, part), part, zero_left(part)) : {P.Word64{U32.or(h, part), U32.or(l, 0)} == P.Word64{U32.or(h, _), U32.or(l, 0)} : P.Word64}
      {==}

def add(+i: U32, +d: U32, w: P.Word64) -> {P.varint.add(i, d, w) == A.union(w, P.varint.add(i, d, P.Word64{0, 0})) : P.Word64}:
  insert(U32.is_lt(i, 5), i, d, w)

def shl_shl(+a: Nat, +b: Nat, +w: U32) -> {U32.shln(U32.shln(w, a), b) == U32.shln(w, Nat.add(b, a)) : U32}:
  +left = U32.shln(U32.shln(w, a), b)
  +right = U32.shln(w, Nat.add(b, a))
  T.word_eq(left, right,
    (%Equal.sym(Word(32n), F.word(left), F.wshl(b, 32n, F.wshl(a, 32n, F.word(w))), F.word_shl_shl(a, b, w)) : {_ == F.word(right) : Word(32n)};
    %Equal.sym(Word(32n), F.word(right), F.wshl(Nat.add(b, a), 32n, F.word(w)), F.word_shln(Nat.add(b, a), w)) : {F.wshl(b, 32n, F.wshl(a, 32n, F.word(w))) == _ : Word(32n)};
    S.shl_add(b, a, 32n, F.word(w))))


def left_bound(+s: Nat, +k: Nat, +w: U32, fit: Width.Fits(k, w)) -> Width.Fits(Nat.add(s, k), U32.shln(w, s)):
  +bits = F.word(w)
  %Equal.sym(Word(32n), F.word(U32.shln(w, s)), F.wshl(s, 32n, bits), F.word_shln(s, w)) : {F.low(32n, Nat.add(s, k), _) == _ : Word(32n)}
  %fit : {F.low(32n, Nat.add(s, k), F.wshl(s, 32n, _)) == F.wshl(s, 32n, _) : Word(32n)}
  F.shifted_low_prefix(32n, s, k, bits)

def low_lane(+k: Nat, +d: U32, hd: Width.Fits(7n, d), range: N.le(Nat.add(k, 7n), 25n)) ->
    {A.shift(P.Word64{0, U32.shln(d, k)}) == P.Word64{0, U32.shln(d, Nat.add(7n, k))} : P.Word64}:
  +l = U32.shln(d, k)
  +fits = Width.grow(Nat.add(k, 7n), 25n, l, range, left_bound(k, 7n, d, hd))
  +hi_eq = F.prefix_shr_zero(l, 25, F.prefix_clean(l, 25, fits))
  A.pair_eq(U32.or(0, U32.shrn(l, 25n)), 0, U32.shln(l, 7n), U32.shln(d, Nat.add(7n, k)),
    Equal.trans(U32, U32.or(0, U32.shrn(l, 25n)), U32.shrn(l, 25n), 0, zero_left(U32.shrn(l, 25n)), hi_eq), shl_shl(k, 7n, d))

def high_lane(+k: Nat, +d: U32) ->
    {A.shift(P.Word64{U32.shln(d, k), 0}) == P.Word64{U32.shln(d, Nat.add(7n, k)), 0} : P.Word64}:
  +h = U32.shln(d, k)
  A.pair_eq(U32.or(U32.shln(h, 7n), 0), U32.shln(d, Nat.add(7n, k)), 0, 0,
    Equal.trans(U32, U32.or(U32.shln(h, 7n), 0), U32.shln(h, 7n), U32.shln(d, Nat.add(7n, k)), T.or_zero(U32.shln(h, 7n)), shl_shl(k, 7n, d)), {==})

def carry21(+d: U32, fit: Width.Fits(7n, d)) -> {U32.shrn(U32.shln(d, 21n), 25n) == U32.shrn(d, 4n) : U32}:
  +w = F.word(d)
  +a = U32.shrn(U32.shln(d, 21n), 25n)
  +b = U32.shrn(d, 4n)
  +clean : Width.Fits(11n, d) = Width.grow(7n, 11n, d, {==}, fit)
  T.word_eq(a, b,
    (%Equal.sym(Word(32n), F.word(a), F.wshr(25n, 32n, F.wshl(21n, 32n, w)), F.word_shr_shl(21n, 25n, d)) : {_ == F.word(b) : Word(32n)};
    %F.wshr_add(4n, 21n, 32n, F.wshl(21n, 32n, w)) : {_ == F.word(b) : Word(32n)};
    %Equal.sym(Word(32n), F.wshr(21n, 32n, F.wshl(21n, 32n, w)), F.low(32n, 11n, w), F.shr_shl(32n, 21n, 11n, w, {==})) : {F.wshr(4n, 32n, _) == F.word(b) : Word(32n)};
    %Equal.sym(Word(32n), F.low(32n, 11n, w), w, clean) : {F.wshr(4n, 32n, _) == F.word(b) : Word(32n)};
    Equal.sym(Word(32n), F.word(b), F.wshr(4n, 32n, w), F.word_shrn(4n, d))))

def cross_in(+d: U32, clean: Width.Fits(7n, d)) ->
    {A.shift(P.Word64{0, U32.shln(d, 21n)}) == P.Word64{U32.shrn(d, 4n), U32.shln(d, 28n)} : P.Word64}:
  +lo = U32.shln(d, 21n)
  A.pair_eq(U32.or(0, U32.shrn(lo, 25n)), U32.shrn(d, 4n), U32.shln(lo, 7n), U32.shln(d, 28n),
    Equal.trans(U32, U32.or(0, U32.shrn(lo, 25n)), U32.shrn(lo, 25n), U32.shrn(d, 4n), zero_left(U32.shrn(lo, 25n)), carry21(d, clean)), shl_shl(21n, 7n, d))

def carry28(+d: U32) -> {U32.shrn(U32.shln(d, 28n), 25n) == U32.shln(U32.and(d, 15), 3n) : U32}:
  +x = U32.shln(d, 3n)
  +a = U32.shrn(U32.shln(x, 25n), 25n)
  +b = U32.shln(U32.and(d, 15), 3n)
  %shl_shl(3n, 25n, d) : {U32.shrn(_, 25n) == b : U32}
  T.word_eq(a, b,
    (%Equal.sym(Word(32n), F.word(a), F.wshr(25n, 32n, F.wshl(25n, 32n, F.word(x))), F.word_shr_shl(25n, 25n, x)) : {_ == F.word(b) : Word(32n)};
    %Equal.sym(Word(32n), F.wshr(25n, 32n, F.wshl(25n, 32n, F.word(x))), F.low(32n, 7n, F.word(x)), F.shr_shl(32n, 25n, 7n, F.word(x), {==})) : {_ == F.word(b) : Word(32n)};
    %Equal.sym(Word(32n), F.word(x), F.wshl(3n, 32n, F.word(d)), F.word_shln(3n, d)) : {F.low(32n, 7n, _) == F.word(b) : Word(32n)};
    %Equal.sym(Word(32n), F.low(32n, 7n, F.wshl(3n, 32n, F.word(d))), F.wshl(3n, 32n, F.low(32n, 4n, F.word(d))), F.low_wshl(3n, 32n, 4n, F.word(d))) : {_ == F.word(b) : Word(32n)};
    %Equal.sym(Word(32n), F.word(b), F.wshl(3n, 32n, F.word(U32.and(d, 15))), F.word_shln(3n, U32.and(d, 15))) : {F.wshl(3n, 32n, F.low(32n, 4n, F.word(d))) == _ : Word(32n)};
    %Equal.sym(U32, U32.and(d, 15), U32{F.low(32n, 4n, F.word(d))}, F.and_mask_word(d, 4)) : {F.wshl(3n, 32n, F.low(32n, 4n, F.word(d))) == F.wshl(3n, 32n, F.word(_)) : Word(32n)};
    {==}))

def rejoin4(+d: U32) -> {U32.or(U32.shln(U32.shrn(d, 4n), 4n), U32.and(d, 15)) == d : U32}:
  +r = U32.shrn(d, 4n)
  +x = U32.shln(r, 4n)
  +y = U32.and(d, 15)
  +w = F.word(d)
  T.word_eq(U32.or(x, y), d,
    (%Equal.sym(Word(32n), F.word(U32.or(x, y)), Word.or(32n, F.word(x), F.word(y)), F.word_or(x, y)) : {_ == w : Word(32n)};
    %Equal.sym(Word(32n), F.word(x), F.wshl(4n, 32n, F.word(r)), F.word_shln(4n, r)) : {Word.or(32n, _, F.word(y)) == w : Word(32n)};
    %Equal.sym(Word(32n), F.word(r), F.wshr(4n, 32n, w), F.word_shrn(4n, d)) : {Word.or(32n, F.wshl(4n, 32n, _), F.word(y)) == w : Word(32n)};
    %Equal.sym(Word(32n), F.wshl(4n, 32n, F.wshr(4n, 32n, w)), F.clear_low(32n, 4n, w), F.shl_shr(32n, 4n, w)) : {Word.or(32n, _, F.word(y)) == w : Word(32n)};
    %Equal.sym(U32, y, U32{F.low(32n, 4n, w)}, F.and_mask_word(d, 4)) : {Word.or(32n, F.clear_low(32n, 4n, w), F.word(_)) == w : Word(32n)};
    %Equal.sym(Word(32n), Word.or(32n, F.clear_low(32n, 4n, w), F.low(32n, 4n, w)), Word.or(32n, F.low(32n, 4n, w), F.clear_low(32n, 4n, w)), F.word_or_comm(32n, F.clear_low(32n, 4n, w), F.low(32n, 4n, w))) : {_ == w : Word(32n)};
    F.low_clear(32n, 4n, w)))

def high35(+d: U32) -> {U32.or(U32.shln(U32.shrn(d, 4n), 7n), U32.shln(U32.and(d, 15), 3n)) == U32.shln(d, 3n) : U32}:
  +high = U32.shln(U32.shrn(d, 4n), 4n)
  +low = U32.and(d, 15)
  %shl_shl(4n, 3n, U32.shrn(d, 4n)) : {U32.or(_, U32.shln(low, 3n)) == U32.shln(d, 3n) : U32}
  %F.shln_or(3n, high, low) : {_ == U32.shln(d, 3n) : U32}
  Equal.cong(U32, U32, w => U32.shln(w, 3n), U32.or(high, low), d, rejoin4(d))

def low35(+d: U32) -> {U32.shln(U32.shln(d, 28n), 7n) == 0 : U32}:
  +w = F.word(d)
  +l = U32.shln(d, 35n)
  %Equal.sym(U32, U32.shln(U32.shln(d, 28n), 7n), l, shl_shl(28n, 7n, d)) : {_ == 0 : U32}
  T.word_eq(l, 0,
    (%Equal.sym(Word(32n), F.word(l), F.wshl(35n, 32n, w), F.word_shln(35n, d)) : {_ == Word.zero(32n) : Word(32n)};
    %F.low_all(32n, F.wshl(35n, 32n, w)) : {_ == Word.zero(32n) : Word(32n)};
    F.low_zero_weaken(32n, 32n, 35n, F.wshl(35n, 32n, w), {==}, F.low_shift_zero(32n, 35n, w))))

def cross_out(+d: U32) -> {A.shift(P.Word64{U32.shrn(d, 4n), U32.shln(d, 28n)}) == P.Word64{U32.shln(d, 3n), 0} : P.Word64}:
  +h = U32.shln(U32.shrn(d, 4n), 7n)
  +t = U32.shln(d, 28n)
  A.pair_eq(U32.or(h, U32.shrn(t, 25n)), U32.shln(d, 3n), U32.shln(t, 7n), 0,
    (%Equal.sym(U32, U32.shrn(t, 25n), U32.shln(U32.and(d, 15), 3n), carry28(d)) : {U32.or(h, _) == U32.shln(d, 3n) : U32}; high35(d)), low35(d))

def slot(+i: Nat, d: U32) -> P.Word64:
  P.varint.add(U32.from_nat(i), d, P.Word64{0, 0})

def digit(i: Nat, +d: U32) -> P.Word64:
  match i:
    case 0n: P.Word64{0, d}
    case 1n: P.Word64{0, U32.shln(d, 7n)}
    case 2n: P.Word64{0, U32.shln(d, 14n)}
    case 3n: P.Word64{0, U32.shln(d, 21n)}
    case 4n: P.Word64{U32.shrn(d, 4n), U32.shln(d, 28n)}
    case 5n: P.Word64{U32.shln(d, 3n), 0}
    case 6n: P.Word64{U32.shln(d, 10n), 0}
    case 7n: P.Word64{U32.shln(d, 17n), 0}
    case 8n: P.Word64{U32.shln(d, 24n), 0}
    case 9n+p: P.Word64{U32.shln(d, 31n), 0}

def at_low(+shift: Nat, +d: U32) -> {P.Word64{0, U32.or(0, U32.shln(d, shift))} == P.Word64{0, U32.shln(d, shift)} : P.Word64}:
  A.pair_eq(0, 0, U32.or(0, U32.shln(d, shift)), U32.shln(d, shift), {==}, zero_left(U32.shln(d, shift)))

def at_high(+shift: Nat, +d: U32) -> {P.Word64{U32.or(0, U32.shln(d, shift)), 0} == P.Word64{U32.shln(d, shift), 0} : P.Word64}:
  A.pair_eq(U32.or(0, U32.shln(d, shift)), U32.shln(d, shift), 0, 0, zero_left(U32.shln(d, shift)), {==})

def beyond(+k: Nat, h: N.lt(10n+k, 10n)) -> Empty:
  N.lt_irrefl(10n+k)(N.lt_of_lt_of_le(10n+k, 10n, 10n+k, h, N.le_add_right(10n, k)))

def position(i: Nat, +d: U32, h: N.lt(i, 10n)) -> {slot(i, d) == digit(i, d) : P.Word64}:
  match i:
    case 0n: at_low(0n, d)
    case 1n: at_low(7n, d)
    case 2n: at_low(14n, d)
    case 3n: at_low(21n, d)
    case 4n:
      A.pair_eq(U32.or(0, U32.shrn(d, 4n)), U32.shrn(d, 4n), U32.or(0, U32.shln(d, 28n)), U32.shln(d, 28n), zero_left(U32.shrn(d, 4n)), zero_left(U32.shln(d, 28n)))
    case 5n: at_high(3n, d)
    case 6n: at_high(10n, d)
    case 7n: at_high(17n, d)
    case 8n: at_high(24n, d)
    case 9n: at_high(31n, d)
    case 10n+ +k: Empty.absurd({slot(10n+k, d) == digit(10n+k, d) : P.Word64}, beyond(k, h))

def next_digit(i: Nat, +d: U32, fit: Width.Fits(7n, d), h: N.lt(1n+i, 10n)) ->
    {A.shift(digit(i, d)) == digit(1n+i, d) : P.Word64}:
  match i:
    case 0n: low_lane(0n, d, fit, {==})
    case 1n: low_lane(7n, d, fit, {==})
    case 2n: low_lane(14n, d, fit, {==})
    case 3n: cross_in(d, fit)
    case 4n: cross_out(d)
    case 5n: high_lane(3n, d)
    case 6n: high_lane(10n, d)
    case 7n: high_lane(17n, d)
    case 8n: high_lane(24n, d)
    case 9n+ +k: Empty.absurd({A.shift(digit(9n+k, d)) == digit(10n+k, d) : P.Word64}, beyond(k, h))

def next(+i: Nat, +d: U32, fit: Width.Fits(7n, d), +h: N.lt(1n+i, 10n)) -> {A.shift(slot(i, d)) == slot(1n+i, d) : P.Word64}:
  %Equal.sym(P.Word64, slot(i, d), digit(i, d), position(i, d, N.lt_of_le_of_lt(i, 1n+i, 10n, N.le_of_lt(i, 1n+i, N.lt_succ_self(i)), h))) :
    {A.shift(_) == slot(1n+i, d) : P.Word64}
  %Equal.sym(P.Word64, slot(1n+i, d), digit(1n+i, d), position(1n+i, d, h)) :
    {A.shift(digit(i, d)) == _ : P.Word64}
  next_digit(i, d, fit, h)
