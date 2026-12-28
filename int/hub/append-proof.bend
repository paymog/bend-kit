# Generated from int/append-proof.bend by python3 scripts/gen-int-hub-proof.py.
import Base
import bend-kit-int@0.3.0.0/int.bend as New
import ../../lemmas/lemmas.bend as L

# How each bit-list operation splits over append: a word of k + m bits is its
# low k bits followed by its high m bits.
def append(n: Nat, -m: Nat, a: Word(n), b: Word(m)) -> Word(Nat.add(n, m)):
  match n:
    case 0n:
      b
    case 1n+p:
      match a:
        case WCon{h, t}:
          WCon{h, append(p, m, t, b)}

# w with c as a new top bit.
def pad(n: Nat, c: Bool, w: Word(n)) -> Word(1n+n):
  match n:
    case 0n:
      WCon{c, WNil{}}
    case 1n+p:
      match w:
        case WCon{h, t}:
          WCon{h, pad(p, c, t)}

def con(+p: Nat, +h: Bool, +x: Word(p), +y: Word(p), e: {x == y : Word(p)}) -> {WCon{h, x} == WCon{h, y} : Word(1n+p)}:
  Equal.cong(Word(p), Word(1n+p), w => WCon{h, w}, x, y, e)

def not(k: Nat, +m: Nat, a: Word(k), +b: Word(m)) ->
  {Word.not(Nat.add(k, m), append(k, m, a, b)) == append(k, m, Word.not(k, a), Word.not(m, b)) : Word(Nat.add(k, m))}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{x, +t}:
      con(Nat.add(p, m), Bool.not(x), Word.not(Nat.add(p, m), append(p, m, t, b)),
        append(p, m, Word.not(p, t), Word.not(m, b)), not(p, m, t, b))

def and(k: Nat, +m: Nat, a: Word(k), +b: Word(m), c: Word(k), +d: Word(m)) ->
  {Word.and(Nat.add(k, m), append(k, m, a, b), append(k, m, c, d)) ==
    append(k, m, Word.and(k, a, c), Word.and(m, b, d)) : Word(Nat.add(k, m))}:
  match k a c:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+ +p WCon{x, +t} WCon{y, +u}:
      con(Nat.add(p, m), Bool.and(x, y), Word.and(Nat.add(p, m), append(p, m, t, b), append(p, m, u, d)),
        append(p, m, Word.and(p, t, u), Word.and(m, b, d)), and(p, m, t, b, u, d))

def xor(k: Nat, +m: Nat, a: Word(k), +b: Word(m), c: Word(k), +d: Word(m)) ->
  {Word.xor(Nat.add(k, m), append(k, m, a, b), append(k, m, c, d)) ==
    append(k, m, Word.xor(k, a, c), Word.xor(m, b, d)) : Word(Nat.add(k, m))}:
  match k a c:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+ +p WCon{x, +t} WCon{y, +u}:
      con(Nat.add(p, m), Bool.xor(x, y), Word.xor(Nat.add(p, m), append(p, m, t, b), append(p, m, u, d)),
        append(p, m, Word.xor(p, t, u), Word.xor(m, b, d)), xor(p, m, t, b, u, d))

def or(k: Nat, +m: Nat, a: Word(k), +b: Word(m), c: Word(k), +d: Word(m)) ->
  {Word.or(Nat.add(k, m), append(k, m, a, b), append(k, m, c, d)) ==
    append(k, m, Word.or(k, a, c), Word.or(m, b, d)) : Word(Nat.add(k, m))}:
  match k a c:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+ +p WCon{x, +t} WCon{y, +u}:
      con(Nat.add(p, m), Bool.or(x, y), Word.or(Nat.add(p, m), append(p, m, t, b), append(p, m, u, d)),
        append(p, m, Word.or(p, t, u), Word.or(m, b, d)), or(p, m, t, b, u, d))

# The high words decide the order; equal high words leave it to the low ones.
def cmp_step(hi: Cmp, x: Bool, y: Bool, lo: Cmp) ->
  {Word.cmp.fin(x, y, New.W64.cmp.then(hi, lo)) == New.W64.cmp.then(hi, Word.cmp.fin(x, y, lo)) : Cmp}:
  match hi:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def cmp_end(hi: Cmp) -> {hi == New.W64.cmp.then(hi, EQ{}) : Cmp}:
  match hi:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def cmp(k: Nat, +m: Nat, a: Word(k), +b: Word(m), c: Word(k), +d: Word(m)) ->
  {Word.cmp(Nat.add(k, m), append(k, m, a, b), append(k, m, c, d)) == New.W64.cmp.then(Word.cmp(m, b, d), Word.cmp(k, a, c)) : Cmp}:
  match k a c:
    case 0n WNil{} WNil{}:
      cmp_end(Word.cmp(m, b, d))
    case 1n+ +p WCon{+x, +t} WCon{+y, +u}:
      Equal.trans(Cmp, Word.cmp.fin(x, y, Word.cmp(Nat.add(p, m), append(p, m, t, b), append(p, m, u, d))),
        Word.cmp.fin(x, y, New.W64.cmp.then(Word.cmp(m, b, d), Word.cmp(p, t, u))),
        New.W64.cmp.then(Word.cmp(m, b, d), Word.cmp.fin(x, y, Word.cmp(p, t, u))),
        Equal.cong(Cmp, Cmp, v => Word.cmp.fin(x, y, v), Word.cmp(Nat.add(p, m), append(p, m, t, b), append(p, m, u, d)),
          New.W64.cmp.then(Word.cmp(m, b, d), Word.cmp(p, t, u)), cmp(p, m, t, b, u, d)),
        cmp_step(Word.cmp(m, b, d), x, y, Word.cmp(p, t, u)))

def full(x: Bool, y: Bool, c: Bool) -> {(Bool.xor(x, Bool.xor(y, c)), L.maj(x, y, c)) == Bool.full_add(x, y, c) : Bool & Bool}:
  match x y c:
    case False{} False{} _:
      {==}
    case False{} True{} _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} _:
      {==}

def adc(k: Nat, +m: Nat, a: Word(k), +b: Word(m), c: Word(k), +d: Word(m), +i: Bool) ->
  {Word.adc(Nat.add(k, m), append(k, m, a, b), append(k, m, c, d), False{}, i) ==
    append(k, m, Word.adc(k, a, c, False{}, i), Word.adc(m, b, d, False{}, L.carry(k, a, c, i))) : Word(Nat.add(k, m))}:
  match k a c:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+ +p WCon{+x, +t} WCon{+y, +u}:
      %full(x, y, i) :
        {Word.adc.con(Nat.add(p, m), append(p, m, t, b), append(p, m, u, d), False{}, _) ==
          append(1n+p, m, Word.adc.con(p, t, u, False{}, _), Word.adc(m, b, d, False{}, L.carry(p, t, u, L.maj(x, y, i)))) :
          Word(1n+Nat.add(p, m))}
      con(Nat.add(p, m), Bool.xor(x, Bool.xor(y, i)),
        Word.adc(Nat.add(p, m), append(p, m, t, b), append(p, m, u, d), False{}, L.maj(x, y, i)),
        append(p, m, Word.adc(p, t, u, False{}, L.maj(x, y, i)), Word.adc(m, b, d, False{}, L.carry(p, t, u, L.maj(x, y, i)))),
        adc(p, m, t, b, u, d, L.maj(x, y, i)))

def shl_put(k: Nat, +m: Nat, +c: Bool, a: Word(k), +b: Word(m)) ->
  {Word.shl.put(Nat.add(k, m), c, append(k, m, a, b)) ==
    append(k, m, Word.shl.put(k, c, a), Word.shl.put(m, L.shl_carry(k, c, a), b)) : Word(Nat.add(k, m))}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+x, +t}:
      con(Nat.add(p, m), c, Word.shl.put(Nat.add(p, m), x, append(p, m, t, b)),
        append(p, m, Word.shl.put(p, x, t), Word.shl.put(m, L.shl_carry(p, x, t), b)), shl_put(p, m, x, t, b))

# Padding the top bit c of a word whose high part is h then u.
def shr_pad(k: Nat, +m: Nat, +c: Bool, t: Word(k), +h: Bool, +u: Word(m)) ->
  {pad(Nat.add(k, 1n+m), c, append(k, 1n+m, t, WCon{h, u})) == append(1n+k, 1n+m, pad(k, h, t), pad(m, c, u)) :
    Word(1n+Nat.add(k, 1n+m))}:
  match k t:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+x, +s}:
      con(1n+Nat.add(p, 1n+m), x, pad(Nat.add(p, 1n+m), c, append(p, 1n+m, s, WCon{h, u})),
        append(1n+p, 1n+m, pad(p, h, s), pad(m, c, u)), shr_pad(p, m, c, s, h, u))

