import Base
import ./regex.bend as R
import ../bits/field-proof.bend as F
import ./utf8-proof.bend as U
import ../encoding/utf8-arithmetic-proof.bend as A
import ../encoding/utf8-spec.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

# Strip a low prefix while retaining any mask on the higher bits.
def mask.prefix(+n: Nat, +d: Nat, +low: Word(n), +high: Word(d), +mask: Word(d)) ->
    {Word.and(Nat.add(n, d), U.prefix(n, d, low, high), U.prefix(n, d, Word.zero(n), mask)) ==
      U.prefix(n, d, Word.zero(n), Word.and(d, high, mask)) : Word(Nat.add(n, d))}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      WCon{+b, +tail} = low
      %Equal.sym(Bool, Bool.and(b, False{}), False{}, F.and_false(b)) : {WCon{_, Word.and(Nat.add(k, d), U.prefix(k, d, tail, high), U.prefix(k, d, Word.zero(k), mask))} ==
        WCon{False{}, U.prefix(k, d, Word.zero(k), Word.and(d, high, mask))} : Word(1n+Nat.add(k, d))}
      +a = Word.and(Nat.add(k, d), U.prefix(k, d, tail, high), U.prefix(k, d, Word.zero(k), mask))
      +z = U.prefix(k, d, Word.zero(k), Word.and(d, high, mask))
      %Equal.sym(Word(Nat.add(k, d)), a, z, mask.prefix(k, d, tail, high, mask)) :
        {WCon{False{}, _} == WCon{False{}, z} : Word(1n+Nat.add(k, d))}
      {==}

def tag.high(+lo: Bool, +hi: Bool, +rest: Word(24n)) ->
    {Word.and(26n, WCon{lo, WCon{hi, rest}}, WCon{True{}, WCon{True{}, Word.zero(24n)}}) ==
      WCon{lo, WCon{hi, Word.zero(24n)}} : Word(26n)}:
  %Equal.sym(Bool, Bool.and(lo, True{}), lo, F.and_true(lo)) : {WCon{_, WCon{Bool.and(hi, True{}), Word.and(24n, rest, Word.zero(24n))}} ==
    WCon{lo, WCon{hi, Word.zero(24n)}} : Word(26n)}
  %Equal.sym(Bool, Bool.and(hi, True{}), hi, F.and_true(hi)) : {WCon{lo, WCon{_, Word.and(24n, rest, Word.zero(24n))}} ==
    WCon{lo, WCon{hi, Word.zero(24n)}} : Word(26n)}
  %Equal.sym(Word(24n), Word.and(24n, rest, Word.zero(24n)), Word.zero(24n), F.word_and_zero(24n, rest)) : {WCon{lo, WCon{hi, _}} == WCon{lo, WCon{hi, Word.zero(24n)}} : Word(26n)}
  {==}

def tag.mask(+lo: Bool, +hi: Bool, +rest: Word(24n), +low: Word(6n)) ->
    {U32.and(U32{U.prefix(6n, 26n, low, WCon{lo, WCon{hi, rest}})}, 192) ==
      U32{U.prefix(6n, 26n, Word.zero(6n), WCon{lo, WCon{hi, Word.zero(24n)}})} : U32}:
  +high : Word(26n) = WCon{lo, WCon{hi, rest}}
  +mask : Word(26n) = WCon{True{}, WCon{True{}, Word.zero(24n)}}
  %Equal.sym(Word(32n), Word.and(32n, U.prefix(6n, 26n, low, high), U.prefix(6n, 26n, Word.zero(6n), mask)),
    U.prefix(6n, 26n, Word.zero(6n), Word.and(26n, high, mask)), mask.prefix(6n, 26n, low, high, mask)) : {U32{_} ==
    U32{U.prefix(6n, 26n, Word.zero(6n), WCon{lo, WCon{hi, Word.zero(24n)}})} : U32}
  %Equal.sym(Word(26n), Word.and(26n, high, mask), WCon{lo, WCon{hi, Word.zero(24n)}}, tag.high(lo, hi, rest)) : {U32{U.prefix(6n, 26n, Word.zero(6n), _)} ==
    U32{U.prefix(6n, 26n, Word.zero(6n), WCon{lo, WCon{hi, Word.zero(24n)}})} : U32}
  {==}

def tag.decide(lo: Bool, hi: Bool) ->
    {U32.is_eq(U32{U.prefix(6n, 26n, Word.zero(6n), WCon{lo, WCon{hi, Word.zero(24n)}})}, 128) ==
      U32.is_eq(U32{WCon{lo, WCon{hi, Word.zero(30n)}}}, 2) : Bool}:
  match lo hi:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def split(+b: U32) -> {R.cont(b) == U32.is_eq(U32.and(U32.shrn(b, 6n), 3), 2) : Bool}:
  match b:
    case U32{WCon{+a, WCon{+b, WCon{+c, WCon{+d, WCon{+e, WCon{+f, WCon{+lo, WCon{+hi, +tail}}}}}}}}}:
      +low : Word(6n) = WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WNil{}}}}}}}
      +value : U32 = U32{U.prefix(6n, 26n, low, WCon{lo, WCon{hi, tail}})}
      +masked : U32 = U32{U.prefix(6n, 26n, Word.zero(6n), WCon{lo, WCon{hi, Word.zero(24n)}})}
      %Equal.sym(U32, U32.and(value, 192), masked, tag.mask(lo, hi, tail, low)) : {U32.is_eq(_, 128) == U32.is_eq(U32.and(U32.shrn(value, 6n), 3), 2) : Bool}
      %Equal.sym(U32, U32.and(U32.shrn(value, 6n), 3), U32{F.low(32n, 2n, F.word(U32.shrn(value, 6n)))}, F.and_mask_word(U32.shrn(value, 6n), 2)) :
        {U32.is_eq(U32{U.prefix(6n, 26n, Word.zero(6n), WCon{lo, WCon{hi, Word.zero(24n)}})}, 128) == U32.is_eq(_, 2) : Bool}
      tag.decide(lo, hi)

def small(+b: U32, h: {U32.is_le(b, 127) == True{} : Bool}) -> {R.cont(b) == False{} : Bool}:
  +q = U32.shrn(b, 6n)
  +le = A.shift6.le(b, 127, h)
  +under = A.le.under(q, 1, 2, le, {==})
  %Equal.sym(Bool, R.cont(b), U32.is_eq(U32.and(q, 3), 2), split(b)) : {_ == False{} : Bool}
  %Equal.sym(U32, U32.and(q, 3), q,
    F.and_mask_small(q, 2, {==}, A.lt.nat(q, 4, A.le.under(q, 1, 4, le, {==})))) : {U32.is_eq(_, 2) == False{} : Bool}
  A.ne.lt(q, 2, under)

def large(+b: U32, lo: {U32.is_le(192, b) == True{} : Bool},
    hi: {U32.is_le(b, 255) == True{} : Bool}) -> {R.cont(b) == False{} : Bool}:
  +q = U32.shrn(b, 6n)
  +le = A.shift6.le(b, 255, hi)
  +gt = A.le.trans(3, U32.shrn(192, 6n), q, {==}, A.shift6.le(192, b, lo))
  %Equal.sym(Bool, R.cont(b), U32.is_eq(U32.and(q, 3), 2), split(b)) : {_ == False{} : Bool}
  %Equal.sym(U32, U32.and(q, 3), q,
    F.and_mask_small(q, 2, {==}, A.lt.nat(q, 4, A.le.under(q, 3, 4, le, {==})))) : {U32.is_eq(_, 2) == False{} : Bool}
  A.ne.gt(q, 2, A.le.over(2, 3, q, {==}, gt))

def lead(+tag: U32, +q: U32, +max: U32, +top: U32, lo: {U32.is_le(192, tag) == True{} : Bool},
    hi: {U32.is_le(top, 255) == True{} : Bool}, +leq: {U32.is_le(q, max) == True{} : Bool},
    sum: {U32.to_nat(top) == Nat.add(U32.to_nat(tag), U32.to_nat(max)) : Nat},
    fit: N.le(Nat.add(U32.to_nat(tag), U32.to_nat(max)), 256n)) ->
    {R.cont((tag + q : U32)) == False{} : Bool}:
  +b = (tag + q : U32)
  +add = A.tag.nat(tag, q, max, leq, fit)
  +low = A.le.tag(tag, q, 0, tag, A.u32.le(0, q, N.zero_le(U32.to_nat(q))),
    Equal.sym(Nat, Nat.add(U32.to_nat(tag), 0n), U32.to_nat(tag), N.add_zero(U32.to_nat(tag))), add)
  large(b, A.le.trans(192, tag, b, lo, low), A.le.trans(b, top, 255, A.tag.le(tag, q, max, top, leq, sum, add), hi))

def ascii(+c: U32, a: {U32.is_lt(c, 128) == True{} : Bool}) -> {R.cont(c) == False{} : Bool}:
  small(c, A.lt.prev(c, 128, 127, {==}, {==}, a))

def two(+c: U32, h: {U32.is_le(c, 2047) == True{} : Bool}) -> {R.cont(U.two.lead(c)) == False{} : Bool}:
  lead(192, U32.shrn(c, 6n), 31, 223, {==}, {==}, A.shift6.le(c, 2047, h), {==}, {==})

def three(+c: U32, h: {U32.is_le(c, 65535) == True{} : Bool}) -> {R.cont(U.three.lead(c)) == False{} : Bool}:
  lead(224, U32.shrn(c, 12n), 15, 239, {==}, {==}, A.shift12.le(c, 65535, h), {==}, {==})

def four(+c: U32, h: {U32.is_le(c, 1114111) == True{} : Bool}) -> {R.cont(U.four.lead(c)) == False{} : Bool}:
  lead(240, U32.shrn(c, 18n), 4, 244, {==}, {==}, A.shift18.le(c, 1114111, h), {==}, {==})

def digit(+c: U32, +shift: Nat) -> {R.cont(S.digit(c, shift)) == True{} : Bool}:
  %Equal.sym(U32, S.digit(c, shift), S.digit(U32.shrn(c, shift), 0n), U.digit.shift(c, shift)) :
    {R.cont(_) == True{} : Bool}
  U.cont.digit(U32.shrn(c, shift))
