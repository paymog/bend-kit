import Base
import ./lead-bit-proof.bend as Bit
import ./regex.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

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

def Zero(l: Lane, +w: U32) -> Data:
  match l:
    case Low{}:
      {take(8n, 24n, Bit.word(w)) == Word.zero(8n) : Word(8n)}
    case Second{}:
      {take(8n, 16n, drop(8n, 24n, Bit.word(w))) == Word.zero(8n) : Word(8n)}
    case Third{}:
      {take(8n, 8n, drop(16n, 16n, Bit.word(w))) == Word.zero(8n) : Word(8n)}
    case High{}:
      {take(8n, 0n, drop(24n, 8n, Bit.word(w))) == Word.zero(8n) : Word(8n)}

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
