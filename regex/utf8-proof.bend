import Base
import ./regex.bend as R
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# Reassemble a scalar one continuation digit at a time, as the byte matcher does.
def split(+c: U32) -> {((U32.shrn(c, 6n) << 6n) .|. (c .&. 63) : U32) == c : U32}:
  %F.high_field(6, c, {==}) : {((U32.shrn(c, 6n) << 6n) .|. _ : U32) == c : U32}
  F.u32_recombine_right(6n, 26n, c, {==})

def splice(+c: U32) -> {((U32.shrn(c, 6n) << 6n) .|. (S.digit(c, 0n) .&. 63) : U32) == c : U32}:
  %Equal.sym(U32, A.payload(S.digit(c, 0n)), A.payload(c), A.digit.payload(c)) : {((U32.shrn(c, 6n) << 6n) .|. _ : U32) == c : U32}
  split(c)

def prefix(+n: Nat, +d: Nat, w: Word(n), tail: Word(d)) -> Word(Nat.add(n, d)):
  match n:
    case 0n:
      tail
    case 1n+k:
      WCon{b, t} = w
      WCon{b, prefix(k, d, t, tail)}

def cont.low.word(+w: Word(32n)) -> {R.cont((128 .|. U32{F.low(32n, 6n, w)} : U32)) == True{} : Bool}:
  match w:
    case WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, _}}}}}}:
      %Equal.sym(Word(6n), Word.and(6n, WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WNil{}}}}}}}, Word.zero(6n)), Word.zero(6n), F.word_and_zero(6n, WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WNil{}}}}}}})) :
        {U32.is_eq(U32{prefix(6n, 26n, _, WCon{False{}, WCon{True{}, Word.zero(24n)}})}, 128) == True{} : Bool}
      {==}

def cont.low(+b: U32) -> {R.cont((128 .|. (b .&. 63) : U32)) == True{} : Bool}:
  match b:
    case U32{+w}:
      %Equal.sym(U32, (U32{w} .&. 63 : U32), U32{F.low(32n, 6n, w)}, F.and_mask_word(U32{w}, 6)) : {R.cont((128 .|. _ : U32)) == True{} : Bool}
      cont.low.word(w)

def digit.tag(+c: U32) -> {U32.shrn(S.digit(c, 0n), 6n) == 2 : U32}:
  +b = S.digit(c, 0n)
  +e = F.shrn_nat(b, 6n)
  +d = L.div_unique(64n, 2n, U32.to_nat(A.payload(c)), U32.to_nat(b), {==}, A.payload.lt(c), Equal.sym(Nat, U32.to_nat(b), 128n+U32.to_nat(A.payload(c)), A.digit.nat(c)))
  L.u32_to_nat_inj(U32.shrn(b, 6n), 2, Equal.trans(Nat, U32.to_nat(U32.shrn(b, 6n)), Nat.div(U32.to_nat(b), 64n), 2n, e, Equal.sym(Nat, 2n, Nat.div(U32.to_nat(b), 64n), d)))

def cont.digit(+c: U32) -> {R.cont(S.digit(c, 0n)) == True{} : Bool}:
  +b = S.digit(c, 0n)
  %split(b) : {R.cont(_) == True{} : Bool}
  %Equal.sym(U32, U32.shrn(b, 6n), 2, digit.tag(c)) : {R.cont(((_ << 6n) .|. (b .&. 63) : U32)) == True{} : Bool}
  cont.low(b)

def digit.shift(+c: U32, +s: Nat) -> {S.digit(c, s) == S.digit(U32.shrn(c, s), 0n) : U32}:
  {==}

def untag2(+c: U32, hi: {U32.is_le(c, 2047) == True{} : Bool}) -> {((192 + U32.shrn(c, 6n)) .&. 31 : U32) == U32.shrn(c, 6n) : U32}:
  +q = U32.shrn(c, 6n)
  +h = A.shift6.le(c, 2047, hi)
  A.tag.payload(192, q, 5, 6n, 32n, {==}, {==}, {==}, A.lt.nat(q, 32, A.le.succ(q, 32, 31, {==}, {==}, h)), A.tag.nat(192, q, 31, h, {==}))

def untag3(+c: U32, hi: {U32.is_le(c, 65535) == True{} : Bool}) -> {((224 + U32.shrn(c, 12n)) .&. 15 : U32) == U32.shrn(c, 12n) : U32}:
  +q = U32.shrn(c, 12n)
  +h = A.shift12.le(c, 65535, hi)
  A.tag.payload(224, q, 4, 14n, 16n, {==}, {==}, {==}, A.lt.nat(q, 16, A.le.succ(q, 16, 15, {==}, {==}, h)), A.tag.nat(224, q, 15, h, {==}))

def untag4(+c: U32, hi: {U32.is_le(c, 1114111) == True{} : Bool}) -> {((240 + U32.shrn(c, 18n)) .&. 7 : U32) == U32.shrn(c, 18n) : U32}:
  +q = U32.shrn(c, 18n)
  +h = A.shift18.le(c, 1114111, hi)
  A.tag.payload(240, q, 3, 30n, 8n, {==}, {==}, {==}, A.lt.nat(q, 8, A.le.under(q, 4, 8, h, {==})), A.tag.nat(240, q, 4, h, {==}))

def shifted6(+q: U32, +p: U32) -> {((((q << 6n) .|. p) << 6n) : U32) == ((q << 12n) .|. (p << 6n) : U32) : U32}:
  F.shln_or(6n, (q << 6n : U32), p)

def shifted12(+q: U32, +p: U32) -> {((((q << 12n) .|. p) << 6n) : U32) == ((q << 18n) .|. (p << 6n) : U32) : U32}:
  F.shln_or(6n, (q << 12n : U32), p)

def two.value(+b0: U32, +b1: U32) -> U32:
  (((b0 .&. 31) << 6n) .|. (b1 .&. 63) : U32)

def three.value(+b0: U32, +b1: U32, +b2: U32) -> U32:
  ((((b0 .&. 15) << 12n) .|. ((b1 .&. 63) << 6n)) .|. (b2 .&. 63) : U32)

def four.value(+b0: U32, +b1: U32, +b2: U32, +b3: U32) -> U32:
  (((((b0 .&. 7) << 18n) .|. ((b1 .&. 63) << 12n)) .|. ((b2 .&. 63) << 6n)) .|. (b3 .&. 63) : U32)

def two.lead(+c: U32) -> U32:
  (192 + U32.shrn(c, 6n) : U32)

def three.lead(+c: U32) -> U32:
  (224 + U32.shrn(c, 12n) : U32)

def four.lead(+c: U32) -> U32:
  (240 + U32.shrn(c, 18n) : U32)

def two.inverse(+c: U32, h: {U32.is_le(c, 2047) == True{} : Bool}) -> {two.value(two.lead(c), S.digit(c, 0n)) == c : U32}:
  %Equal.sym(U32, (two.lead(c) .&. 31 : U32), U32.shrn(c, 6n), untag2(c, h)) : {((_ << 6n) .|. (S.digit(c, 0n) .&. 63) : U32) == c : U32}
  splice(c)

def splice.shift(+c: U32, +s: Nat) -> {((U32.shrn(c, Nat.add(s, 6n)) << 6n) .|. (S.digit(c, s) .&. 63) : U32) == U32.shrn(c, s) : U32}:
  %A.shifted(c, s, 6n) : {((_ << 6n) .|. (S.digit(c, s) .&. 63) : U32) == U32.shrn(c, s) : U32}
  %Equal.sym(U32, S.digit(c, s), S.digit(U32.shrn(c, s), 0n), digit.shift(c, s)) :
    {((U32.shrn(U32.shrn(c, s), 6n) << 6n) .|. (_ .&. 63) : U32) == U32.shrn(c, s) : U32}
  splice(U32.shrn(c, s))

def three.inverse(+c: U32, h: {U32.is_le(c, 65535) == True{} : Bool}) -> {three.value(three.lead(c), S.digit(c, 6n), S.digit(c, 0n)) == c : U32}:
  +p = (S.digit(c, 6n) .&. 63 : U32)
  +r = (S.digit(c, 0n) .&. 63 : U32)
  +q = U32.shrn(c, 12n)
  %Equal.sym(U32, (three.lead(c) .&. 15 : U32), q, untag3(c, h)) : {(((_ << 12n) .|. (p << 6n)) .|. r : U32) == c : U32}
  %shifted6(q, p) : {(_ .|. r : U32) == c : U32}
  %Equal.sym(U32, ((q << 6n) .|. p : U32), U32.shrn(c, 6n), splice.shift(c, 6n)) : {((_ << 6n) .|. r : U32) == c : U32}
  splice(c)

def four.inverse(+c: U32, h: {U32.is_le(c, 1114111) == True{} : Bool}) -> {four.value(four.lead(c), S.digit(c, 12n), S.digit(c, 6n), S.digit(c, 0n)) == c : U32}:
  +p = (S.digit(c, 12n) .&. 63 : U32)
  +q = (S.digit(c, 6n) .&. 63 : U32)
  +r = (S.digit(c, 0n) .&. 63 : U32)
  +x = U32.shrn(c, 18n)
  %Equal.sym(U32, (four.lead(c) .&. 7 : U32), x, untag4(c, h)) : {((((_ << 18n) .|. (p << 12n)) .|. (q << 6n)) .|. r : U32) == c : U32}
  %shifted12(x, (p << 6n : U32)) : {((_ .|. (q << 6n)) .|. r : U32) == c : U32}
  %shifted6(x, p) : {((((_ << 6n) .|. (q << 6n))) .|. r : U32) == c : U32}
  %Equal.sym(U32, ((x << 6n) .|. p : U32), U32.shrn(c, 12n), splice.shift(c, 12n)) :
    {((((_ << 6n) << 6n) .|. (q << 6n)) .|. r : U32) == c : U32}
  %F.shln_or(6n, (U32.shrn(c, 12n) << 6n : U32), q) : {(_ .|. r : U32) == c : U32}
  %Equal.sym(U32, ((U32.shrn(c, 12n) << 6n) .|. q : U32), U32.shrn(c, 6n), splice.shift(c, 6n)) : {((_ << 6n) .|. r : U32) == c : U32}
  splice(c)

# Decode guards, separated from payload restoration so each proof changes one
# argument of dec.pick at a time.
def good2(+b0: U32, +b1: U32, +c: U32) -> Bool:
  U32.is_le(192, b0) && U32.is_lt(b0, 224) && R.cont(b1) && U32.is_le(128, c)

def good3(+b0: U32, +b1: U32, +b2: U32, +c: U32) -> Bool:
  U32.is_le(224, b0) && U32.is_lt(b0, 240) && R.cont(b1) && R.cont(b2) && U32.is_le(2048, c) && (U32.is_lt(c, 55296) || U32.is_lt(57343, c))

def good4(+b0: U32, +b1: U32, +b2: U32, +b3: U32, +c: U32) -> Bool:
  U32.is_le(240, b0) && U32.is_lt(b0, 248) && R.cont(b1) && R.cont(b2) && R.cont(b3) && U32.is_le(65536, c) && U32.is_le(c, 1114111)

def finish(+b0: U32, +b1: U32, +b2: U32, +b3: U32, +x: U32, +y: U32, +z: U32) -> R.Dc:
  R.dec.pick(good2(b0, b1, x), good3(b0, b1, b2, y), good4(b0, b1, b2, b3, z), x, y, z)

def expose(+b0: U32, +b1: U32, +b2: U32, +b3: U32) -> {R.dec.n(b0, b1, b2, b3) == finish(b0, b1, b2, b3, two.value(b0, b1), three.value(b0, b1, b2), four.value(b0, b1, b2, b3)) : R.Dc}:
  {==}

def good2.yes(+b0: U32, +c: U32, lo: {U32.is_le(192, b0) == True{} : Bool}, hi: {U32.is_lt(b0, 224) == True{} : Bool}, bound: {U32.is_le(128, c) == True{} : Bool}) -> {good2(b0, S.digit(c, 0n), c) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(192, b0), True{}, lo) : {_ && U32.is_lt(b0, 224) && R.cont(S.digit(c, 0n)) && U32.is_le(128, c) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(b0, 224), True{}, hi) : {_ && R.cont(S.digit(c, 0n)) && U32.is_le(128, c) == True{} : Bool}
  %Equal.sym(Bool, R.cont(S.digit(c, 0n)), True{}, cont.digit(c)) : {_ && U32.is_le(128, c) == True{} : Bool}
  bound

def two.selected(+b0: U32, +b1: U32, +b2: U32, +b3: U32, +c: U32, ok: {good2(b0, b1, c) == True{} : Bool}, eq: {two.value(b0, b1) == c : U32}) -> {R.dec.n(b0, b1, b2, b3) == R.Dc{c, 2} : R.Dc}:
  +y = three.value(b0, b1, b2)
  +z = four.value(b0, b1, b2, b3)
  %Equal.sym(R.Dc, R.dec.n(b0, b1, b2, b3), finish(b0, b1, b2, b3, two.value(b0, b1), y, z), expose(b0, b1, b2, b3)) : {_ == R.Dc{c, 2} : R.Dc}
  %Equal.sym(U32, two.value(b0, b1), c, eq) : {finish(b0, b1, b2, b3, _, y, z) == R.Dc{c, 2} : R.Dc}
  %Equal.sym(Bool, good2(b0, b1, c), True{}, ok) : {R.dec.pick(_, good3(b0, b1, b2, y), good4(b0, b1, b2, b3, z), c, y, z) == R.Dc{c, 2} : R.Dc}
  {==}

# Bytes after the scalar cannot alter its decoding.
def decode.two(+c: U32, +next: U32, +after: U32, lo: {U32.is_le(128, c) == True{} : Bool}, +hi: {U32.is_le(c, 2047) == True{} : Bool}) -> {R.dec.n(two.lead(c), S.digit(c, 0n), next, after) == R.Dc{c, 2} : R.Dc}:
  +q = U32.shrn(c, 6n)
  +b = two.lead(c)
  +h = A.shift6.le(c, 2047, hi)
  +sum = A.tag.nat(192, q, 31, h, {==})
  +bl = A.le.tag(192, q, 0, 192, A.u32.le(0, q, N.zero_le(U32.to_nat(q))), {==}, sum)
  +bh = A.le.under(b, 223, 224, A.tag.le(192, q, 31, 223, h, {==}, sum), {==})
  two.selected(b, S.digit(c, 0n), next, after, c, good2.yes(b, c, bl, bh, lo), two.inverse(c, hi))

def both(+p: Bool, +q: Bool, hp: {p == True{} : Bool}, hq: {q == True{} : Bool}) -> {p && q == True{} : Bool}:
  %Equal.sym(Bool, p, True{}, hp) : {_ && q == True{} : Bool}
  hq

def cont.shift(+c: U32, +s: Nat) -> {R.cont(S.digit(c, s)) == True{} : Bool}:
  %Equal.sym(U32, S.digit(c, s), S.digit(U32.shrn(c, s), 0n), digit.shift(c, s)) : {R.cont(_) == True{} : Bool}
  cont.digit(U32.shrn(c, s))

def good2.no(+b0: U32, +b1: U32, +c: U32, h: {U32.is_le(224, b0) == True{} : Bool}) -> {good2(b0, b1, c) == False{} : Bool}:
  +lo = U32.is_le(192, b0)
  %Equal.sym(Bool, U32.is_lt(b0, 224), False{}, A.not.lt(b0, 224, h)) : {lo && _ && R.cont(b1) && U32.is_le(128, c) == False{} : Bool}
  %Equal.sym(Bool, lo && False{}, False{}, F.and_false(lo)) : {_ && R.cont(b1) && U32.is_le(128, c) == False{} : Bool}
  {==}

def good3.no(+b0: U32, +b1: U32, +b2: U32, +c: U32, h: {U32.is_le(240, b0) == True{} : Bool}) -> {good3(b0, b1, b2, c) == False{} : Bool}:
  +lo = U32.is_le(224, b0)
  +sc = U32.is_lt(c, 55296) || U32.is_lt(57343, c)
  %Equal.sym(Bool, U32.is_lt(b0, 240), False{}, A.not.lt(b0, 240, h)) : {lo && _ && R.cont(b1) && R.cont(b2) && U32.is_le(2048, c) && sc == False{} : Bool}
  %Equal.sym(Bool, lo && False{}, False{}, F.and_false(lo)) : {_ && R.cont(b1) && R.cont(b2) && U32.is_le(2048, c) && sc == False{} : Bool}
  {==}

def outside_surrogates(low: Bool, +c: U32, eq: {U32.is_le(c, 55295) == low : Bool}, ok: {low || U32.is_le(57344, c) == True{} : Bool}) -> {U32.is_lt(c, 55296) || U32.is_lt(57343, c) == True{} : Bool}:
  match low:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(c, 55296), True{}, A.le.under(c, 55295, 55296, eq, {==})) : {_ || U32.is_lt(57343, c) == True{} : Bool}
      {==}
    case False{}:
      +a = U32.is_lt(c, 55296)
      %Equal.sym(Bool, U32.is_lt(57343, c), True{}, A.le.over(57343, 57344, c, {==}, ok)) : {a || _ == True{} : Bool}
      B.or_true(a)

def good3.yes(+b0: U32, +c: U32, lo: {U32.is_le(224, b0) == True{} : Bool}, hi: {U32.is_lt(b0, 240) == True{} : Bool},
  bound: {U32.is_le(2048, c) == True{} : Bool}, scalar: {U32.is_le(c, 55295) || U32.is_le(57344, c) == True{} : Bool}) -> {good3(b0, S.digit(c, 6n), S.digit(c, 0n), c) == True{} : Bool}:
  +tag = U32.is_le(224, b0) && U32.is_lt(b0, 240)
  +d1 = R.cont(S.digit(c, 6n))
  +d2 = R.cont(S.digit(c, 0n))
  +base = (((tag && d1) && d2) && U32.is_le(2048, c))
  +ok = both((tag && d1) && d2, U32.is_le(2048, c),
    both(tag && d1, d2, both(tag, d1, both(U32.is_le(224, b0), U32.is_lt(b0, 240), lo, hi), cont.shift(c, 6n)), cont.digit(c)), bound)
  both(base, U32.is_lt(c, 55296) || U32.is_lt(57343, c), ok, outside_surrogates(U32.is_le(c, 55295), c, {==}, scalar))

def three.selected(+b0: U32, +b1: U32, +b2: U32, +b3: U32, +c: U32, lo: {U32.is_le(224, b0) == True{} : Bool}, ok: {good3(b0, b1, b2, c) == True{} : Bool}, eq: {three.value(b0, b1, b2) == c : U32}) -> {R.dec.n(b0, b1, b2, b3) == R.Dc{c, 3} : R.Dc}:
  +x = two.value(b0, b1)
  +z = four.value(b0, b1, b2, b3)
  %Equal.sym(R.Dc, R.dec.n(b0, b1, b2, b3), finish(b0, b1, b2, b3, x, three.value(b0, b1, b2), z), expose(b0, b1, b2, b3)) : {_ == R.Dc{c, 3} : R.Dc}
  %Equal.sym(U32, three.value(b0, b1, b2), c, eq) : {finish(b0, b1, b2, b3, x, _, z) == R.Dc{c, 3} : R.Dc}
  %Equal.sym(Bool, good2(b0, b1, x), False{}, good2.no(b0, b1, x, lo)) : {R.dec.pick(_, good3(b0, b1, b2, c), good4(b0, b1, b2, b3, z), x, c, z) == R.Dc{c, 3} : R.Dc}
  %Equal.sym(Bool, good3(b0, b1, b2, c), True{}, ok) : {R.dec.pick(False{}, _, good4(b0, b1, b2, b3, z), x, c, z) == R.Dc{c, 3} : R.Dc}
  {==}

def decode.three(+c: U32, +next: U32, lo: {U32.is_le(2048, c) == True{} : Bool}, +hi: {U32.is_le(c, 65535) == True{} : Bool},
  scalar: {U32.is_le(c, 55295) || U32.is_le(57344, c) == True{} : Bool}) -> {R.dec.n(three.lead(c), S.digit(c, 6n), S.digit(c, 0n), next) == R.Dc{c, 3} : R.Dc}:
  +q = U32.shrn(c, 12n)
  +b = three.lead(c)
  +h = A.shift12.le(c, 65535, hi)
  +sum = A.tag.nat(224, q, 15, h, {==})
  +bl = A.le.tag(224, q, 0, 224, A.u32.le(0, q, N.zero_le(U32.to_nat(q))), {==}, sum)
  +bh = A.le.under(b, 239, 240, A.tag.le(224, q, 15, 239, h, {==}, sum), {==})
  three.selected(b, S.digit(c, 6n), S.digit(c, 0n), next, c, bl, good3.yes(b, c, bl, bh, lo, scalar), three.inverse(c, hi))

def good4.yes(+b0: U32, +c: U32, lo: {U32.is_le(240, b0) == True{} : Bool}, hi: {U32.is_lt(b0, 248) == True{} : Bool},
  sc_lo: {U32.is_le(65536, c) == True{} : Bool}, sc_hi: {U32.is_le(c, 1114111) == True{} : Bool}) -> {good4(b0, S.digit(c, 12n), S.digit(c, 6n), S.digit(c, 0n), c) == True{} : Bool}:
  +tag = U32.is_le(240, b0) && U32.is_lt(b0, 248)
  +d1 = R.cont(S.digit(c, 12n))
  +d2 = R.cont(S.digit(c, 6n))
  +d3 = R.cont(S.digit(c, 0n))
  +digits = ((tag && d1) && d2) && d3
  +ok = both((tag && d1) && d2, d3, both(tag && d1, d2,
    both(tag, d1, both(U32.is_le(240, b0), U32.is_lt(b0, 248), lo, hi), cont.shift(c, 12n)), cont.shift(c, 6n)), cont.digit(c))
  both(digits && U32.is_le(65536, c), U32.is_le(c, 1114111), both(digits, U32.is_le(65536, c), ok, sc_lo), sc_hi)

def four.selected(+b0: U32, +b1: U32, +b2: U32, +b3: U32, +c: U32, +lo: {U32.is_le(240, b0) == True{} : Bool}, ok: {good4(b0, b1, b2, b3, c) == True{} : Bool}, eq: {four.value(b0, b1, b2, b3) == c : U32}) -> {R.dec.n(b0, b1, b2, b3) == R.Dc{c, 4} : R.Dc}:
  +x = two.value(b0, b1)
  +y = three.value(b0, b1, b2)
  %Equal.sym(R.Dc, R.dec.n(b0, b1, b2, b3), finish(b0, b1, b2, b3, x, y, four.value(b0, b1, b2, b3)), expose(b0, b1, b2, b3)) : {_ == R.Dc{c, 4} : R.Dc}
  %Equal.sym(U32, four.value(b0, b1, b2, b3), c, eq) : {finish(b0, b1, b2, b3, x, y, _) == R.Dc{c, 4} : R.Dc}
  %Equal.sym(Bool, good2(b0, b1, x), False{}, good2.no(b0, b1, x, A.le.trans(224, 240, b0, {==}, lo))) : {R.dec.pick(_, good3(b0, b1, b2, y), good4(b0, b1, b2, b3, c), x, y, c) == R.Dc{c, 4} : R.Dc}
  %Equal.sym(Bool, good3(b0, b1, b2, y), False{}, good3.no(b0, b1, b2, y, lo)) : {R.dec.pick(False{}, _, good4(b0, b1, b2, b3, c), x, y, c) == R.Dc{c, 4} : R.Dc}
  %Equal.sym(Bool, good4(b0, b1, b2, b3, c), True{}, ok) : {R.dec.pick(False{}, False{}, _, x, y, c) == R.Dc{c, 4} : R.Dc}
  {==}

def decode.four(+c: U32, lo: {U32.is_le(65536, c) == True{} : Bool}, +hi: {U32.is_le(c, 1114111) == True{} : Bool}) -> {R.dec.n(four.lead(c), S.digit(c, 12n), S.digit(c, 6n), S.digit(c, 0n)) == R.Dc{c, 4} : R.Dc}:
  +q = U32.shrn(c, 18n)
  +b = four.lead(c)
  +h = A.shift18.le(c, 1114111, hi)
  +sum = A.tag.nat(240, q, 4, h, {==})
  +bl = A.le.tag(240, q, 0, 240, A.u32.le(0, q, N.zero_le(U32.to_nat(q))), {==}, sum)
  +bh = A.le.under(b, 244, 248, A.tag.le(240, q, 4, 244, h, {==}, sum), {==})
  four.selected(b, S.digit(c, 12n), S.digit(c, 6n), S.digit(c, 0n), c, bl, good4.yes(b, c, bl, bh, lo, hi), four.inverse(c, hi))
