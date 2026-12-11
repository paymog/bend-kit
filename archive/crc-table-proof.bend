import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as MB
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-hash@0.3.2.4/hash.bend as H
import ./crc-reference.bend as Ref

def cat(n: Nat, +a: Word(n), +b: Word(24n)) -> Word(Nat.add(n, 24n)):
  match n:
    case 0n: b
    case 1n+p:
      match a:
        case WCon{h, t}: WCon{h, cat(p, t, b)}

def widen(a: Word(8n)) -> Word(32n):
  cat(8n, a, Word.zero(24n))

def append(n: Nat, bit: Bool, w: Word(n)) -> Word(1n+n):
  match n:
    case 0n: WCon{bit, WNil{}}
    case 1n+p:
      match w:
        case WCon{h, t}: WCon{h, append(p, bit, t)}

def push(b: Bool, w: Word(8n)) -> Word(8n):
  match w:
    case WCon{h, t}: append(7n, b, t)

def pack(n: Nat, w: Word(n), +prefix: Word(8n)) -> Word(8n):
  match n:
    case 0n: prefix
    case 1n+p:
      match w:
        case WCon{b, t}: pack(p, t, push(b, prefix))

def exact(+w: Word(8n)) -> {pack(8n, w, Word.zero(8n)) == w : Word(8n)}:
  match w:
    case WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}: {==}

def expected(+steps: Nat, w: Word(8n)) -> U32:
  U32{Ref.advance(steps, widen(w))}

def check(~tab: @+i: U32 -> U32, +steps: Nat, n: Nat, +prefix: Word(8n)) -> Bool:
  match n:
    case 0n:
      U32.is_eq(tab(U32{widen(prefix)}), expected(steps, prefix))
    case 1n+ +p:
      Bool.and(check(~tab, steps, p, push(False{}, prefix)), check(~tab, steps, p, push(True{}, prefix)))

def sound(~tab: @+i: U32 -> U32, +steps: Nat, n: Nat, w: Word(n), +prefix: Word(8n),
    +h: {check(~tab, steps, n, prefix) == True{} : Bool}) ->
    {tab(U32{widen(pack(n, w, prefix))}) == expected(steps, pack(n, w, prefix)) : U32}:
  match n:
    case 0n:
      +a = tab(U32{widen(prefix)})
      +b = expected(steps, prefix)
      L.u32_to_nat_inj(a, b, N.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b), (%L.u32_is_eq_nat(a, b) : {_ == True{} : Bool}; h)))
    case 1n+ +p:
      match w:
        case WCon{False{}, tail}:
          +zero = check(~tab, steps, p, push(False{}, prefix))
          +one = check(~tab, steps, p, push(True{}, prefix))
          sound(~tab, steps, p, tail, push(False{}, prefix), MB.eq_true_of_and_left(zero, one, h))
        case WCon{True{}, tail}:
          +zero = check(~tab, steps, p, push(False{}, prefix))
          +one = check(~tab, steps, p, push(True{}, prefix))
          sound(~tab, steps, p, tail, push(True{}, prefix), MB.eq_true_of_and_right(zero, one, h))

def table(~tab: @+i: U32 -> U32, +steps: Nat, +w: Word(8n), h: {check(~tab, steps, 8n, Word.zero(8n)) == True{} : Bool}) ->
    {tab(U32{widen(w)}) == expected(steps, w) : U32}:
  %exact(w) : {tab(U32{widen(_)}) == expected(steps, _) : U32}
  sound(~tab, steps, 8n, w, Word.zero(8n), h)

def first(+w: Word(8n)) -> {H.crc.tab(U32{widen(w)}) == expected(8n, w) : U32}:
  table(~H.crc.tab, 8n, w, {==})
