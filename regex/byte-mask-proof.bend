import Base
import ./lead-bit-proof.bend as Bit
import ./regex.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/lemmas.bend as L
import ../encoding/utf8-arithmetic-proof.bend as U
import ../bits/field-proof.bend as Field

def drop(+k: Nat, +n: Nat, w: Word(Nat.add(k, n))) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+p:
      WCon{_, tail} = w
      drop(p, n, tail)

def take(+k: Nat, +n: Nat, w: Word(Nat.add(k, n))) -> Word(k):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{head, tail} = w
      WCon{head, take(p, n, tail)}

def join(+k: Nat, +n: Nat, lo: Word(k), hi: Word(n)) -> Word(Nat.add(k, n)):
  match k:
    case 0n:
      hi
    case 1n+p:
      WCon{head, tail} = lo
      WCon{head, join(p, n, tail, hi)}

def combine(+k: Nat, +n: Nat, +w: Word(Nat.add(k, n))) -> {join(k, n, take(k, n, w), drop(k, n, w)) == w : Word(Nat.add(k, n))}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      WCon{+b, +t} = w
      Equal.cong(Word(Nat.add(p, n)), Word(Nat.add(1n+p, n)), tail => WCon{b, tail}, join(p, n, take(p, n, t), drop(p, n, t)), t, combine(p, n, t))

def one() -> Word(8n):
  WCon{True{}, Word.zero(7n)}

# A borrow from a lower byte can turn zero minus one into zero minus two.
# Both set the top bit of this byte, regardless of the higher bytes.
def zero.byte(+n: Nat, +a: Word(n), +b: Word(n), carry: Bool) ->
    {Bit.bit(8n+n, 7n, Word.adc(8n+n, join(8n, n, Word.zero(8n), a), join(8n, n, one(), b), True{}, carry)) == True{} : Bool}:
  match carry:
    case False{}:
      {==}
    case True{}:
      {==}

def byte(+n: Nat, +a: Word(8n+n), +b: Word(8n+n), +carry: Bool,
    x: {take(8n, n, a) == Word.zero(8n) : Word(8n)}, y: {take(8n, n, b) == one() : Word(8n)}) ->
    {Bit.bit(8n+n, 7n, Word.adc(8n+n, a, b, True{}, carry)) == True{} : Bool}:
  %combine(8n, n, a) : {Bit.bit(8n+n, 7n, Word.adc(8n+n, _, b, True{}, carry)) == True{} : Bool}
  %combine(8n, n, b) : {Bit.bit(8n+n, 7n, Word.adc(8n+n, join(8n, n, take(8n, n, a), drop(8n, n, a)), _, True{}, carry)) == True{} : Bool}
  %Equal.sym(Word(8n), take(8n, n, a), Word.zero(8n), x) :
    {Bit.bit(8n+n, 7n, Word.adc(8n+n, join(8n, n, _, drop(8n, n, a)), join(8n, n, take(8n, n, b), drop(8n, n, b)), True{}, carry)) == True{} : Bool}
  %Equal.sym(Word(8n), take(8n, n, b), one(), y) :
    {Bit.bit(8n+n, 7n, Word.adc(8n+n, join(8n, n, Word.zero(8n), drop(8n, n, a)), join(8n, n, _, drop(8n, n, b)), True{}, carry)) == True{} : Bool}
  zero.byte(n, drop(8n, n, a), drop(8n, n, b), carry)

def carry(r: Bool & Bool) -> Bool:
  (_, c) = r
  c

def adc.bit(+n: Nat, +i: Nat, +a: Bool, +b: Bool, +x: Word(n), +y: Word(n), +c: Bool) ->
    {Bit.bit(1n+n, 1n+i, Word.adc(1n+n, WCon{a, x}, WCon{b, y}, True{}, c)) ==
      Bit.bit(n, i, Word.adc(n, x, y, True{}, carry(Bool.full_add(a, Bool.not(b), c)))) : Bool}:
  match a b c:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def lane(+k: Nat, +n: Nat, +a: Word(Nat.add(k, 8n+n)), +b: Word(Nat.add(k, 8n+n)), +c: Bool,
    x: {take(8n, n, drop(k, 8n+n, a)) == Word.zero(8n) : Word(8n)}, y: {take(8n, n, drop(k, 8n+n, b)) == one() : Word(8n)}) ->
    {Bit.bit(Nat.add(k, 8n+n), Nat.add(k, 7n), Word.adc(Nat.add(k, 8n+n), a, b, True{}, c)) == True{} : Bool}:
  match k:
    case 0n:
      byte(n, a, b, c, x, y)
    case 1n+p:
      WCon{+ah, +at} = a
      WCon{+bh, +bt} = b
      +d = Nat.add(p, 8n+n)
      +nc = carry(Bool.full_add(ah, Bool.not(bh), c))
      +i = Nat.add(p, 7n)
      %Equal.sym(Bool, Bit.bit(1n+d, 1n+i, Word.adc(1n+d, WCon{ah, at}, WCon{bh, bt}, True{}, c)),
        Bit.bit(d, i, Word.adc(d, at, bt, True{}, nc)), adc.bit(d, i, ah, bh, at, bt, c)) : {_ == True{} : Bool}
      lane(p, n, at, bt, nc, x, y)

def dropped.bit(+k: Nat, +n: Nat, +i: Nat, +w: Word(Nat.add(k, n))) ->
    {Bit.bit(Nat.add(k, n), Nat.add(k, i), w) == Bit.bit(n, i, drop(k, n, w)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      WCon{_, t} = w
      dropped.bit(p, n, i, t)

def high.zero(+k: Nat, +n: Nat, +w: Word(Nat.add(k, 8n+n)),
    z: {take(8n, n, drop(k, 8n+n, w)) == Word.zero(8n) : Word(8n)}) ->
    {Bit.bit(Nat.add(k, 8n+n), Nat.add(k, 7n), w) == False{} : Bool}:
  +tail = drop(k, 8n+n, w)
  %Equal.sym(Bool, Bit.bit(Nat.add(k, 8n+n), Nat.add(k, 7n), w), Bit.bit(8n+n, 7n, tail), dropped.bit(k, 8n+n, 7n, w)) :
    {_ == False{} : Bool}
  %combine(8n, n, tail) : {Bit.bit(8n+n, 7n, _) == False{} : Bool}
  %Equal.sym(Word(8n), take(8n, n, tail), Word.zero(8n), z) : {Bit.bit(8n+n, 7n, join(8n, n, _, drop(8n, n, tail))) == False{} : Bool}
  {==}

def flag.word(+k: Nat, +n: Nat, +w: Word(Nat.add(k, 8n+n)), +ones: Word(Nat.add(k, 8n+n)), +tops: Word(Nat.add(k, 8n+n)),
    +z: {take(8n, n, drop(k, 8n+n, w)) == Word.zero(8n) : Word(8n)},
    y: {take(8n, n, drop(k, 8n+n, ones)) == one() : Word(8n)}, m: {Bit.bit(Nat.add(k, 8n+n), Nat.add(k, 7n), tops) == True{} : Bool},
    fit: N.lt(Nat.add(k, 7n), Nat.add(k, 8n+n))) ->
    {Bit.bit(Nat.add(k, 8n+n), Nat.add(k, 7n), Word.and(Nat.add(k, 8n+n), Word.and(Nat.add(k, 8n+n),
      Word.sub(Nat.add(k, 8n+n), w, ones), Word.not(Nat.add(k, 8n+n), w)), tops)) == True{} : Bool}:
  +d = Nat.add(k, 8n+n)
  +p = Nat.add(k, 7n)
  +v = Word.sub(d, w, ones)
  +nv = Word.not(d, w)
  %Equal.sym(Bool, Bit.bit(d, p, Word.and(d, Word.and(d, v, nv), tops)), Bit.bit(d, p, Word.and(d, v, nv)) && Bit.bit(d, p, tops),
    Bit.and(d, p, Word.and(d, v, nv), tops)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Bit.bit(d, p, tops), True{}, m) : {(Bit.bit(d, p, Word.and(d, v, nv)) && _) == True{} : Bool}
  %Equal.sym(Bool, Bit.bit(d, p, Word.and(d, v, nv)), Bit.bit(d, p, v) && Bit.bit(d, p, nv), Bit.and(d, p, v, nv)) :
    {(_ && True{}) == True{} : Bool}
  %Equal.sym(Bool, Bit.bit(d, p, v), True{}, lane(k, n, w, ones, True{}, z, y)) :
    {((_ && Bit.bit(d, p, nv)) && True{}) == True{} : Bool}
  %Equal.sym(Bool, Bit.bit(d, p, nv), Bool.not(Bit.bit(d, p, w)), Bit.not(d, p, w, fit)) : {(_ && True{}) == True{} : Bool}
  %Equal.sym(Bool, Bit.bit(d, p, w), False{}, high.zero(k, n, w, z)) : {(Bool.not(_) && True{}) == True{} : Bool}
  {==}

type Lane is Data:
  Low{}
  Second{}
  Third{}
  High{}

def index(l: Lane) -> Nat:
  match l:
    case Low{}:
      7n
    case Second{}:
      15n
    case Third{}:
      23n
    case High{}:
      31n

def octet(l: Lane, +w: Word(32n)) -> Word(8n):
  match l:
    case Low{}:
      take(8n, 24n, w)
    case Second{}:
      take(8n, 16n, drop(8n, 24n, w))
    case Third{}:
      take(8n, 8n, drop(16n, 16n, w))
    case High{}:
      take(8n, 0n, drop(24n, 8n, w))

def Zero(l: Lane, +w: U32) -> Data:
  {octet(l, Bit.word(w)) == Word.zero(8n) : Word(8n)}

def mark(+x: U32) -> U32:
  (((x - 16843009) .&. U32.not(x)) .&. 2155905152 : U32)

def marked(l: Lane, +x: U32, zero: Zero(l, x)) -> {Bit.bit(32n, index(l), Bit.word(mark(x))) == True{} : Bool}:
  match l x:
    case Low{} U32{w}:
      flag.word(0n, 24n, w, Bit.word(16843009), Bit.word(2155905152), zero, {==}, {==}, {==})
    case Second{} U32{w}:
      flag.word(8n, 16n, w, Bit.word(16843009), Bit.word(2155905152), zero, {==}, {==}, {==})
    case Third{} U32{w}:
      flag.word(16n, 8n, w, Bit.word(16843009), Bit.word(2155905152), zero, {==}, {==}, {==})
    case High{} U32{w}:
      flag.word(24n, 0n, w, Bit.word(16843009), Bit.word(2155905152), zero, {==}, {==}, {==})

def next(+w: U32, +b: U32) -> U32:
  mark(U32.xor(w, (b * 16843009 : U32)))

def Marked(+l: Lane, +v: U32) -> Data:
  {Bit.bit(32n, index(l), Bit.word(v)) == True{} : Bool}

def word.or(+a: U32, +b: U32) -> {Word.or(32n, Bit.word(a), Bit.word(b)) == Bit.word(U32.or(a, b)) : Word(32n)}:
  U32{_} = a
  U32{_} = b
  {==}

def or.left(+l: Lane, +a: U32, +b: U32, h: Marked(l, a)) -> Marked(l, U32.or(a, b)):
  +p = index(l)
  +x = Bit.word(a)
  +y = Bit.word(b)
  %word.or(a, b) : {Bit.bit(32n, p, _) == True{} : Bool}
  %Equal.sym(Bool, Bit.bit(32n, p, Word.or(32n, x, y)), Bit.bit(32n, p, x) || Bit.bit(32n, p, y), Bit.or(32n, p, x, y)) :
    {_ == True{} : Bool}
  %Equal.sym(Bool, Bit.bit(32n, p, x), True{}, h) : {(_ || Bit.bit(32n, p, y)) == True{} : Bool}
  {==}

def true.right(b: Bool) -> {(b || True{}) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def or.right(+l: Lane, +a: U32, +b: U32, h: Marked(l, b)) -> Marked(l, U32.or(a, b)):
  +p = index(l)
  +x = Bit.word(a)
  +y = Bit.word(b)
  %word.or(a, b) : {Bit.bit(32n, p, _) == True{} : Bool}
  %Equal.sym(Bool, Bit.bit(32n, p, Word.or(32n, x, y)), Bit.bit(32n, p, x) || Bit.bit(32n, p, y), Bit.or(32n, p, x, y)) :
    {_ == True{} : Bool}
  %Equal.sym(Bool, Bit.bit(32n, p, y), True{}, h) : {(Bit.bit(32n, p, x) || _) == True{} : Bool}
  true.right(Bit.bit(32n, p, x))

def keep(xs: List<&2, U32>, +l: Lane, +w: U32, +acc: U32, has: Marked(l, acc)) -> Marked(l, R.swar.has(xs, w, acc)):
  match xs:
    case Nil{}:
      has
    case Con{+b, rest}:
      keep(rest, l, w, U32.or(acc, next(w, b)), or.left(l, acc, next(w, b), has))

def Select(xs: List<&2, U32>, idx: Nat, +l: Lane, +w: U32) -> Data:
  match xs idx:
    case Nil{} _:
      Empty
    case Con{b, _} 0n:
      Zero(l, U32.xor(w, (b * 16843009 : U32)))
    case Con{_, rest} 1n+i:
      Select(rest, i, l, w)

def selected(xs: List<&2, U32>, +idx: Nat, +l: Lane, +w: U32, +acc: U32, hit: Select(xs, idx, l, w)) ->
    Marked(l, R.swar.has(xs, w, acc)):
  match xs idx:
    case Nil{} _:
      Empty.absurd(Marked(l, acc), hit)
    case Con{+b, rest} 0n:
      +x = U32.xor(w, (b * 16843009 : U32))
      keep(rest, l, w, U32.or(acc, mark(x)), or.right(l, acc, mark(x), marked(l, x, hit)))
    case Con{+b, rest} 1n+i:
      selected(rest, i, l, w, U32.or(acc, next(w, b)), hit)

def join.value(+k: Nat, +n: Nat, +lo: Word(k), +hi: Word(n)) ->
    {Word.to_nat(Nat.add(k, n), join(k, n, lo, hi)) ==
      Nat.add(Nat.mul(Word.to_nat(n, hi), L.pow2(k)), Word.to_nat(k, lo)) : Nat}:
  match k:
    case 0n:
      +v = Word.to_nat(n, hi)
      %Equal.sym(Nat, Nat.mul(v, 1n), v, N.mul_one(v)) : {v == Nat.add(_, 0n) : Nat}
      Equal.sym(Nat, Nat.add(v, 0n), v, N.add_zero(v))
    case 1n+p:
      WCon{+b, +t} = lo
      +v = Word.to_nat(n, hi)
      +w = Word.to_nat(p, t)
      +s = Nat.mul(v, L.pow2(p))
      +j = Word.to_nat(Nat.add(p, n), join(p, n, t, hi))
      %L.to_nat_con(Nat.add(p, n), b, join(p, n, t, hi)) :
        {_ == Nat.add(Nat.mul(v, Nat.double(L.pow2(p))), Word.to_nat(1n+p, WCon{b, t})) : Nat}
      %L.to_nat_con(p, b, t) : {L.bit(b, j) == Nat.add(Nat.mul(v, Nat.double(L.pow2(p))), _) : Nat}
      %N.mul_double_sym(v, L.pow2(p)) : {L.bit(b, j) == Nat.add(_, L.bit(b, w)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(s), L.bit(b, w)), L.bit(b, Nat.add(s, w)), L.double_add_bit(b, s, w)) :
        {L.bit(b, j) == _ : Nat}
      %join.value(p, n, t, hi) : {L.bit(b, j) == L.bit(b, _) : Nat}
      {==}

def width(k: Nat, +n: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Nat.add(n, width(p, n))

def copies(k: Nat, +n: Nat, +w: Word(n)) -> Word(width(k, n)):
  match k:
    case 0n:
      WNil{}
    case 1n+ +p:
      join(n, width(p, n), w, copies(p, n, w))

def factor(k: Nat, +radix: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Nat.mul(factor(p, radix), radix), 1n)

def copies.step(+v: Nat, +q: Nat, +radix: Nat) ->
    {Nat.add(Nat.mul(Nat.mul(v, q), radix), v) == Nat.mul(v, Nat.add(Nat.mul(q, radix), 1n)) : Nat}:
  %N.mul_assoc_sym(v, q, radix) : {Nat.add(_, v) == Nat.mul(v, Nat.add(Nat.mul(q, radix), 1n)) : Nat}
  %N.mul_add_sym(v, Nat.mul(q, radix), 1n) : {Nat.add(Nat.mul(v, Nat.mul(q, radix)), v) == _ : Nat}
  %Equal.sym(Nat, Nat.mul(v, 1n), v, N.mul_one(v)) :
    {Nat.add(Nat.mul(v, Nat.mul(q, radix)), v) == Nat.add(Nat.mul(v, Nat.mul(q, radix)), _) : Nat}
  {==}

def copies.value(k: Nat, +n: Nat, +w: Word(n)) ->
    {Word.to_nat(width(k, n), copies(k, n, w)) == Nat.mul(Word.to_nat(n, w), factor(k, L.pow2(n))) : Nat}:
  match k:
    case 0n:
      N.mul_zero_sym(Word.to_nat(n, w))
    case 1n+ +p:
      +v = Word.to_nat(n, w)
      +d = L.pow2(n)
      +head = Word.to_nat(width(p, n), copies(p, n, w))
      %Equal.sym(Nat, Word.to_nat(width(1n+p, n), copies(1n+p, n, w)), Nat.add(Nat.mul(head, d), v),
        join.value(n, width(p, n), w, copies(p, n, w))) : {_ == Nat.mul(v, factor(1n+p, d)) : Nat}
      %Equal.sym(Nat, head, Nat.mul(v, factor(p, d)), copies.value(p, n, w)) :
        {Nat.add(Nat.mul(_, d), v) == Nat.mul(v, factor(1n+p, d)) : Nat}
      copies.step(v, factor(p, d), d)

def byte.word(w: Word(8n)) -> U32:
  U32{join(8n, 24n, w, Word.zero(24n))}

def single.value(+w: Word(8n)) -> {U32.to_nat(byte.word(w)) == Word.to_nat(8n, w) : Nat}:
  %Equal.sym(Nat, Word.to_nat(32n, Bit.word(byte.word(w))),
    Nat.add(Nat.mul(0n, L.pow2(8n)), Word.to_nat(8n, w)),
    join.value(8n, 24n, w, Word.zero(24n))) : {_ == Word.to_nat(8n, w) : Nat}
  %Equal.sym(Nat, Nat.mul(0n, L.pow2(8n)), 0n, N.zero_mul(L.pow2(8n))) :
    {Nat.add(_, Word.to_nat(8n, w)) == Word.to_nat(8n, w) : Nat}
  {==}

def factor.value(+b: U32, +q: Nat, made: {U32.to_nat(b) == Nat.mul(1n, q) : Nat}) ->
    {U32.to_nat(b) == q : Nat}:
  %N.one_mul(q) : {U32.to_nat(b) == _ : Nat}
  made

def splat.value(+w: Word(8n), +b: U32, +q: Nat, +wide: Word(32n),
    fact: {U32.to_nat(b) == q : Nat},
    enc: {Word.to_nat(32n, wide) == Nat.mul(Word.to_nat(8n, w), q) : Nat}) ->
    {Word.to_nat(32n, wide) == Nat.mul(U32.to_nat(byte.word(w)), U32.to_nat(b)) : Nat}:
  %Equal.sym(Nat, U32.to_nat(byte.word(w)), Word.to_nat(8n, w), single.value(w)) :
    {Word.to_nat(32n, wide) == Nat.mul(_, U32.to_nat(b)) : Nat}
  %Equal.sym(Nat, U32.to_nat(b), q, fact) :
    {Word.to_nat(32n, wide) == Nat.mul(Word.to_nat(8n, w), _) : Nat}
  enc

def mul.with(+a: U32, +b: U32, +w: Word(32n), +cap: Nat,
    mod: {U32.to_nat(U32.mul(a, b)) == Nat.mod(Nat.mul(U32.to_nat(a), U32.to_nat(b)), cap) : Nat},
    fit: N.lt(Word.to_nat(32n, w), cap),
    e: {Word.to_nat(32n, w) == Nat.mul(U32.to_nat(a), U32.to_nat(b)) : Nat}) ->
    {U32.mul(a, b) == U32{w} : U32}:
  +m = Nat.mul(U32.to_nat(a), U32.to_nat(b))
  +v = Word.to_nat(32n, w)
  +r = U32.to_nat(U32.mul(a, b))
  L.u32_to_nat_inj(U32.mul(a, b), U32{w},
    Equal.trans(Nat, r, Nat.mod(m, cap), v, mod,
      (%e : {Nat.mod(_, cap) == v : Nat}; N.mod_eq_of_lt(v, cap, fit))))

def mul.word(+a: U32, +b: U32, +w: Word(32n),
    e: {Word.to_nat(32n, w) == Nat.mul(U32.to_nat(a), U32.to_nat(b)) : Nat}) ->
    {U32.mul(a, b) == U32{w} : U32}:
  mul.with(a, b, w, L.pow2(32n), L.u32_mul_mod(a, b), L.word_to_nat_lt(32n, w), e)

def splat.with(+w: Word(8n), +base: Word(8n), +b: Word(width(4n, 8n)), +q: Nat, +wide: Word(width(4n, 8n)),
    unit: {Word.to_nat(8n, base) == 1n : Nat},
    made: {Word.to_nat(width(4n, 8n), b) == Nat.mul(Word.to_nat(8n, base), q) : Nat},
    enc: {Word.to_nat(width(4n, 8n), wide) == Nat.mul(Word.to_nat(8n, w), q) : Nat}) ->
    {U32.mul(byte.word(w), U32{b}) == U32{wide} : U32}:
  +word : U32 = U32{b}
  +nat = U32.to_nat(word)
  +raw = Equal.trans(Nat, nat, Word.to_nat(32n, b), Nat.mul(Word.to_nat(8n, base), q),
    Equal.sym(Nat, Word.to_nat(32n, b), nat, L.u32_to_nat_word(b)), made)
  +fact : {nat == Nat.mul(1n, q) : Nat} = (%unit : {nat == Nat.mul(_, q) : Nat}; raw)
  mul.word(byte.word(w), word, wide, splat.value(w, word, q, wide, factor.value(word, q, fact), enc))

def splat.from(+w: Word(8n), +base: Word(8n), unit: {Word.to_nat(8n, base) == 1n : Nat}) ->
    {U32.mul(byte.word(w), U32{copies(4n, 8n, base)}) == U32{copies(4n, 8n, w)} : U32}:
  splat.with(w, base, copies(4n, 8n, base), factor(4n, L.pow2(8n)), copies(4n, 8n, w), unit,
    copies.value(4n, 8n, base), copies.value(4n, 8n, w))

# The SWAR multiplier repeats a zero-extended byte in each word lane.
def splat(+w: Word(8n)) -> {U32.mul(byte.word(w), 16843009) == U32{copies(4n, 8n, w)} : U32}:
  splat.from(w, one(), {==})

def take.join(+k: Nat, +n: Nat, +lo: Word(k), +hi: Word(n)) ->
    {take(k, n, join(k, n, lo, hi)) == lo : Word(k)}:
  match k:
    case 0n:
      WNil{} = lo
      {==}
    case 1n+p:
      WCon{+b, +t} = lo
      Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, take(p, n, join(p, n, t, hi)), t, take.join(p, n, t, hi))

def drop.join(+k: Nat, +n: Nat, lo: Word(k), +hi: Word(n)) ->
    {drop(k, n, join(k, n, lo, hi)) == hi : Word(n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      WCon{_, t} = lo
      drop.join(p, n, t, hi)

def take.xor(+k: Nat, +n: Nat, +a: Word(Nat.add(k, n)), +b: Word(Nat.add(k, n))) ->
    {take(k, n, Word.xor(Nat.add(k, n), a, b)) == Word.xor(k, take(k, n, a), take(k, n, b)) : Word(k)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      WCon{+x, +at} = a
      WCon{+y, +bt} = b
      Equal.cong(Word(p), Word(1n+p), t => WCon{Bool.xor(x, y), t},
        take(p, n, Word.xor(Nat.add(p, n), at, bt)), Word.xor(p, take(p, n, at), take(p, n, bt)), take.xor(p, n, at, bt))

def drop.xor(+k: Nat, +n: Nat, +a: Word(Nat.add(k, n)), +b: Word(Nat.add(k, n))) ->
    {drop(k, n, Word.xor(Nat.add(k, n), a, b)) == Word.xor(n, drop(k, n, a), drop(k, n, b)) : Word(n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      WCon{_, at} = a
      WCon{_, bt} = b
      drop.xor(p, n, at, bt)

def xor.self(+k: Nat, +w: Word(k)) -> {Word.xor(k, w, w) == Word.zero(k) : Word(k)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.xor(p, t, t), Word.zero(p), xor.self(p, t))
        case WCon{True{}, +t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.xor(p, t, t), Word.zero(p), xor.self(p, t))

def drop.byte(+k: Nat, +n: Nat, lo: Word(8n), +hi: Word(Nat.add(k, n))) ->
    {drop(8n+k, n, join(8n, Nat.add(k, n), lo, hi)) == drop(k, n, hi) : Word(n)}:
  WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}} = lo
  {==}

def octet.copies(l: Lane, +w: Word(8n)) -> {octet(l, copies(4n, 8n, w)) == w : Word(8n)}:
  match l:
    case Low{}:
      take.join(8n, 24n, w, copies(3n, 8n, w))
    case Second{}:
      %Equal.sym(Word(24n), drop(8n, 24n, copies(4n, 8n, w)), copies(3n, 8n, w),
        drop.join(8n, 24n, w, copies(3n, 8n, w))) : {take(8n, 16n, _) == w : Word(8n)}
      take.join(8n, 16n, w, copies(2n, 8n, w))
    case Third{}:
      %Equal.sym(Word(16n), drop(16n, 16n, copies(4n, 8n, w)), drop(8n, 16n, copies(3n, 8n, w)),
        drop.byte(8n, 16n, w, copies(3n, 8n, w))) : {take(8n, 8n, _) == w : Word(8n)}
      %Equal.sym(Word(16n), drop(8n, 16n, copies(3n, 8n, w)), copies(2n, 8n, w),
        drop.join(8n, 16n, w, copies(2n, 8n, w))) : {take(8n, 8n, _) == w : Word(8n)}
      take.join(8n, 8n, w, copies(1n, 8n, w))
    case High{}:
      %Equal.sym(Word(8n), drop(24n, 8n, copies(4n, 8n, w)), drop(16n, 8n, copies(3n, 8n, w)),
        drop.byte(16n, 8n, w, copies(3n, 8n, w))) : {take(8n, 0n, _) == w : Word(8n)}
      %Equal.sym(Word(8n), drop(16n, 8n, copies(3n, 8n, w)), drop(8n, 8n, copies(2n, 8n, w)),
        drop.byte(8n, 8n, w, copies(2n, 8n, w))) : {take(8n, 0n, _) == w : Word(8n)}
      %Equal.sym(Word(8n), drop(8n, 8n, copies(2n, 8n, w)), copies(1n, 8n, w),
        drop.join(8n, 8n, w, copies(1n, 8n, w))) : {take(8n, 0n, _) == w : Word(8n)}
      take.join(8n, 0n, w, WNil{})

def octet.xor.at(+k: Nat, +n: Nat, +a: Word(Nat.add(k, 8n+n)), +b: Word(Nat.add(k, 8n+n))) ->
    {take(8n, n, drop(k, 8n+n, Word.xor(Nat.add(k, 8n+n), a, b))) ==
      Word.xor(8n, take(8n, n, drop(k, 8n+n, a)), take(8n, n, drop(k, 8n+n, b))) : Word(8n)}:
  +x = drop(k, 8n+n, a)
  +y = drop(k, 8n+n, b)
  %Equal.sym(Word(8n+n), drop(k, 8n+n, Word.xor(Nat.add(k, 8n+n), a, b)), Word.xor(8n+n, x, y),
    drop.xor(k, 8n+n, a, b)) : {take(8n, n, _) == Word.xor(8n, take(8n, n, x), take(8n, n, y)) : Word(8n)}
  take.xor(8n, n, x, y)

def octet.xor(l: Lane, +a: Word(32n), +b: Word(32n)) ->
    {octet(l, Word.xor(32n, a, b)) == Word.xor(8n, octet(l, a), octet(l, b)) : Word(8n)}:
  match l:
    case Low{}:
      octet.xor.at(0n, 24n, a, b)
    case Second{}:
      octet.xor.at(8n, 16n, a, b)
    case Third{}:
      octet.xor.at(16n, 8n, a, b)
    case High{}:
      octet.xor.at(24n, 0n, a, b)

def equal.lane(+l: Lane, +v: Word(8n), +w: U32, h: {octet(l, Bit.word(w)) == v : Word(8n)}) ->
    Zero(l, U32.xor(w, U32.mul(byte.word(v), 16843009))):
  match w:
    case U32{+a}:
      +m = U32.mul(byte.word(v), 16843009)
      +wide = copies(4n, 8n, v)
      %Equal.sym(U32, m, U32{wide}, splat(v)) : Zero(l, U32.xor(U32{a}, _))
      %Equal.sym(Word(8n), octet(l, Word.xor(32n, a, wide)), Word.xor(8n, octet(l, a), octet(l, wide)), octet.xor(l, a, wide)) :
        {_ == Word.zero(8n) : Word(8n)}
      %Equal.sym(Word(8n), octet(l, a), v, h) : {Word.xor(8n, _, octet(l, wide)) == Word.zero(8n) : Word(8n)}
      %Equal.sym(Word(8n), octet(l, wide), v, octet.copies(l, v)) : {Word.xor(8n, v, _) == Word.zero(8n) : Word(8n)}
      xor.self(8n, v)

def At(xs: List<&2, U32>, i: Nat, +b: U32) -> Data:
  match xs i:
    case Nil{} _:
      Empty
    case Con{x, _} 0n:
      {x == b : U32}
    case Con{_, t} 1n+p:
      At(t, p, b)

def select.octet(xs: List<&2, U32>, i: Nat, +l: Lane, +w: U32,
    h: At(xs, i, byte.word(octet(l, Bit.word(w))))) -> Select(xs, i, l, w):
  match xs i:
    case Nil{} _:
      h
    case Con{+x, _} 0n:
      +v = octet(l, Bit.word(w))
      %Equal.sym(U32, x, byte.word(v), h) : Zero(l, U32.xor(w, U32.mul(_, 16843009)))
      equal.lane(l, v, w, {==})
    case Con{_, t} 1n+p:
      select.octet(t, p, l, w, h)

# The shipped word scan cannot miss a lane equal to a listed anchor byte.
def contains(+xs: List<&2, U32>, +i: Nat, +l: Lane, +w: U32,
    h: At(xs, i, byte.word(octet(l, Bit.word(w))))) -> Marked(l, R.swar.has(xs, w, 0)):
  selected(xs, i, l, w, 0, select.octet(xs, i, l, w, h))

def nonzero.if(zero: Bool, +l: Lane, +w: U32, same: {U32.is_eq(w, 0) == zero : Bool}, h: Marked(l, w)) ->
    {Bool.not(zero) == True{} : Bool}:
  match zero:
    case False{}:
      {==}
    case True{}:
      +e = U.eq.word(w, 0, same)
      %Bit.zero(32n, index(l)) : {_ == True{} : Bool}
      %e : {Bit.bit(32n, index(l), Bit.word(_)) == True{} : Bool}
      h

def nonzero(+l: Lane, +w: U32, h: Marked(l, w)) -> {U32.is_ne(w, 0) == True{} : Bool}:
  nonzero.if(U32.is_eq(w, 0), l, w, {==}, h)

def trim(+k: Nat, +n: Nat, w: Word(n)) -> Word(k):
  match k n:
    case 0n _:
      WNil{}
    case 1n+p 0n:
      Word.zero(1n+p)
    case 1n+p 1n+q:
      WCon{h, t} = w
      WCon{h, trim(p, q, t)}

def trim.take(+k: Nat, +n: Nat, +w: Word(Nat.add(k, n))) ->
    {trim(k, Nat.add(k, n), w) == take(k, n, w) : Word(k)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      WCon{+h, +t} = w
      Equal.cong(Word(p), Word(1n+p), z => WCon{h, z},
        trim(p, Nat.add(p, n), t), take(p, n, t), trim.take(p, n, t))

def trim.empty(+k: Nat, w: Word(0n)) -> {trim(k, 0n, w) == Word.zero(k) : Word(k)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      {==}

def trim.pad(+k: Nat, +n: Nat, +w: Word(n)) ->
    {trim(k, 1n+n, Word.shr.pad(n, w)) == trim(k, n, w) : Word(k)}:
  match k n:
    case 0n _:
      {==}
    case 1n+p 0n:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, trim(p, 0n, w), Word.zero(p), trim.empty(p, w))
    case 1n+p 1n+q:
      WCon{+h, +t} = w
      Equal.cong(Word(p), Word(1n+p), z => WCon{h, z},
        trim(p, 1n+q, Word.shr.pad(q, t)), trim(p, q, t), trim.pad(p, q, t))

def trim.shift(+s: Nat, +k: Nat, +n: Nat, +w: Word(Nat.add(s, n))) ->
    {trim(k, Nat.add(s, n), Field.wshr(s, Nat.add(s, n), w)) == trim(k, n, drop(s, n, w)) : Word(k)}:
  match s:
    case 0n:
      {==}
    case 1n+ +p:
      WCon{+h, +t} = w
      +d = Nat.add(p, n)
      +z = Field.wshr(p, d, t)
      %Equal.sym(Word(1n+d), Field.wshr(1n+p, 1n+d, WCon{h, t}), Word.shr.pad(d, z), Field.wshr_con(p, d, h, t)) :
        {trim(k, 1n+d, _) == trim(k, n, drop(p, n, t)) : Word(k)}
      %Equal.sym(Word(k), trim(k, 1n+d, Word.shr.pad(d, z)), trim(k, d, z), trim.pad(k, d, z)) :
        {_ == trim(k, n, drop(p, n, t)) : Word(k)}
      trim.shift(p, k, n, t)

def low.take(+k: Nat, +n: Nat, +w: Word(Nat.add(k, n))) ->
    {Field.low(Nat.add(k, n), k, w) == join(k, n, take(k, n, w), Word.zero(n)) : Word(Nat.add(k, n))}:
  match k:
    case 0n:
      match n:
        case 0n:
          {==}
        case 1n+p:
          {==}
    case 1n+p:
      WCon{+h, +t} = w
      Equal.cong(Word(Nat.add(p, n)), Word(Nat.add(1n+p, n)), z => WCon{h, z},
        Field.low(Nat.add(p, n), p, t), join(p, n, take(p, n, t), Word.zero(n)), low.take(p, n, t))

def mask.byte(+w: Word(32n)) -> {U32.and(U32{w}, 255) == byte.word(trim(8n, 32n, w)) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, w, Field.low_mask(32n, 8n)), Field.low(32n, 8n, w),
    Field.and_low_mask(32n, 8n, w)) : {U32{_} == byte.word(trim(8n, 32n, w)) : U32}
  %Equal.sym(Word(8n), trim(8n, 32n, w), take(8n, 24n, w), trim.take(8n, 24n, w)) :
    {U32{Field.low(32n, 8n, w)} == byte.word(_) : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Field.low(32n, 8n, w), Bit.word(byte.word(take(8n, 24n, w))), low.take(8n, 24n, w))

def trim.shift.take(+s: Nat, +n: Nat, +w: Word(Nat.add(s, 8n+n))) ->
    {trim(8n, Nat.add(s, 8n+n), Field.wshr(s, Nat.add(s, 8n+n), w)) == take(8n, n, drop(s, 8n+n, w)) : Word(8n)}:
  Equal.trans(Word(8n), trim(8n, Nat.add(s, 8n+n), Field.wshr(s, Nat.add(s, 8n+n), w)),
    trim(8n, 8n+n, drop(s, 8n+n, w)), take(8n, n, drop(s, 8n+n, w)),
    trim.shift(s, 8n, 8n+n, w), trim.take(8n, n, drop(s, 8n+n, w)))

def read.lane.at(+s: Nat, +w: U32, +v: Word(8n),
    eq: {trim(8n, 32n, Field.wshr(s, 32n, Bit.word(w))) == v : Word(8n)}) ->
    {U32.and(U32.shrn(w, s), 255) == byte.word(v) : U32}:
  match w:
    case U32{+a}:
      +w : U32 = U32{a}
      +z = Field.wshr(s, 32n, a)
      %Equal.sym(U32, U32.shrn(w, s), U32{z}, Field.shrn_word(s, w)) : {U32.and(_, 255) == byte.word(v) : U32}
      %eq : {U32.and(U32{z}, 255) == byte.word(_) : U32}
      mask.byte(z)

def lane.shift(l: Lane) -> Nat:
  match l:
    case Low{}:
      0n
    case Second{}:
      8n
    case Third{}:
      16n
    case High{}:
      24n

def read.lane(l: Lane, +w: U32) -> {U32.and(U32.shrn(w, lane.shift(l)), 255) == byte.word(octet(l, Bit.word(w))) : U32}:
  match l:
    case Low{}:
      read.lane.at(0n, w, octet(Low{}, Bit.word(w)), trim.shift.take(0n, 24n, Bit.word(w)))
    case Second{}:
      read.lane.at(8n, w, octet(Second{}, Bit.word(w)), trim.shift.take(8n, 16n, Bit.word(w)))
    case Third{}:
      read.lane.at(16n, w, octet(Third{}, Bit.word(w)), trim.shift.take(16n, 8n, Bit.word(w)))
    case High{}:
      read.lane.at(24n, w, octet(High{}, Bit.word(w)), trim.shift.take(24n, 0n, Bit.word(w)))
