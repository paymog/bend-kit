import Base
import bend-kit-hash@0.3.2.4/hash.bend as H
import ../bits/field-proof.bend as F
import ./crc-reference.bend as Ref
import ./crc-linear-proof.bend as Lin
import ./crc-table-proof.bend as Tab

def word_zero_left(n: Nat, w: Word(n)) -> {Word.xor(n, Word.zero(n), w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, +t}:
          %word_zero_left(p, t) : {WCon{b, Word.xor(p, Word.zero(p), t)} == WCon{b, _} : Word(1n+p)}
          {==}

def word0(b: Bool) -> {Bool.xor(b, False{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def split(n: Nat, +a: Word(n), +b: Word(24n)) ->
    {Word.xor(Nat.add(n, 24n), Tab.cat(n, a, Word.zero(24n)), Tab.cat(n, Word.zero(n), b)) == Tab.cat(n, a, b) : Word(Nat.add(n, 24n))}:
  match n:
    case 0n: word_zero_left(24n, b)
    case 1n+ +p:
      match a:
        case WCon{+x, +t}:
          +r = Word.xor(Nat.add(p, 24n), Tab.cat(p, t, Word.zero(24n)), Tab.cat(p, Word.zero(p), b))
          %word0(x) : {WCon{Bool.xor(x, False{}), r} == WCon{_, Tab.cat(p, t, b)} : Word(Nat.add(1n+p, 24n))}
          %split(p, t, b) : {WCon{Bool.xor(x, False{}), r} == WCon{Bool.xor(x, False{}), _} : Word(Nat.add(1n+p, 24n))}
          {==}

def stripe_word(+lo: Word(8n), +hi: Word(24n)) -> {U32{F.low(32n, 8n, Tab.cat(8n, lo, hi))} == U32{Tab.widen(lo)} : U32}:
  match lo:
    case WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}: {==}

def stripe(+lo: Word(8n), +hi: Word(24n)) ->
    {U32.and(U32{Tab.cat(8n, lo, hi)}, 255) == U32{Tab.widen(lo)} : U32}:
  %Equal.sym(U32, U32.and(U32{Tab.cat(8n, lo, hi)}, 255), U32{F.low(32n, 8n, Tab.cat(8n, lo, hi))}, F.and_mask_word(U32{Tab.cat(8n, lo, hi)}, 8)) : {_ == U32{Tab.widen(lo)} : U32}
  stripe_word(lo, hi)

def shifted(+lo: Word(8n), +hi: Word(24n)) ->
    {U32.shrn(U32{Tab.cat(8n, lo, hi)}, 8n) == U32{Ref.advance(8n, Tab.cat(8n, Word.zero(8n), hi))} : U32}:
  match lo:
    case WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}:
      F.shrn_word(8n, U32{Tab.cat(8n, WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}, hi)})

def update(+w: U32) -> U32:
  U32.xor(H.crc.tab(U32.and(w, 255)), U32.shrn(w, 8n))

def byte_parts(+lo: Word(8n), +hi: Word(24n)) ->
    {update(U32{Tab.cat(8n, lo, hi)}) == U32{Ref.advance(8n, Tab.cat(8n, lo, hi))} : U32}:
  +w : U32 = U32{Tab.cat(8n, lo, hi)}
  +a = Tab.widen(lo)
  +b = Tab.cat(8n, Word.zero(8n), hi)
  %Equal.sym(U32, U32.and(w, 255), U32{a}, stripe(lo, hi)) :
    {U32.xor(H.crc.tab(_), U32.shrn(w, 8n)) == U32{Ref.advance(8n, Tab.cat(8n, lo, hi))} : U32}
  %Equal.sym(U32, H.crc.tab(U32{a}), Tab.expected(8n, lo), Tab.first(lo)) :
    {U32.xor(_, U32.shrn(w, 8n)) == U32{Ref.advance(8n, Tab.cat(8n, lo, hi))} : U32}
  %Equal.sym(U32, U32.shrn(w, 8n), U32{Ref.advance(8n, b)}, shifted(lo, hi)) :
    {U32.xor(Tab.expected(8n, lo), _) == U32{Ref.advance(8n, Tab.cat(8n, lo, hi))} : U32}
  %split(8n, lo, hi) : {U32.xor(Tab.expected(8n, lo), U32{Ref.advance(8n, b)}) == U32{Ref.advance(8n, _)} : U32}
  Equal.cong(Word(32n), U32, x => U32{x},
    Word.xor(32n, Ref.advance(8n, a), Ref.advance(8n, b)), Ref.advance(8n, Word.xor(32n, a, b)),
    Equal.sym(Word(32n), Ref.advance(8n, Word.xor(32n, a, b)), Word.xor(32n, Ref.advance(8n, a), Ref.advance(8n, b)), Lin.advance_xor(8n, a, b)))

def byte_update(w: U32) -> {update(w) == U32{Ref.advance(8n, Ref.word(w))} : U32}:
  match w:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, hi}}}}}}}}}:
      byte_parts(WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}, hi)

def shr_xor(+n: Nat, +a: Word(n), +b: Word(n)) ->
    {Word.shr(n, Word.xor(n, a, b)) == Word.xor(n, Word.shr(n, a), Word.shr(n, b)) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      match a b:
        case WCon{x, at} WCon{y, bt}: Lin.pad_xor(p, at, bt)

def shifts_xor(k: Nat, +a: Word(32n), +b: Word(32n)) ->
    {F.wshr(k, 32n, Word.xor(32n, a, b)) == Word.xor(32n, F.wshr(k, 32n, a), F.wshr(k, 32n, b)) : Word(32n)}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      +x = F.wshr(p, 32n, a)
      +y = F.wshr(p, 32n, b)
      %Equal.sym(Word(32n), F.wshr(p, 32n, Word.xor(32n, a, b)), Word.xor(32n, x, y), shifts_xor(p, a, b)) :
        {Word.shr(32n, _) == Word.xor(32n, Word.shr(32n, x), Word.shr(32n, y)) : Word(32n)}
      shr_xor(32n, x, y)

def byte_shr(+b: Word(8n)) -> {F.wshr(8n, 32n, Tab.widen(b)) == Word.zero(32n) : Word(32n)}:
  match b:
    case WCon{a, WCon{b0, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}: {==}

def high(+a: Word(32n), +b: Word(8n)) ->
    {F.wshr(8n, 32n, Word.xor(32n, a, Tab.widen(b))) == F.wshr(8n, 32n, a) : Word(32n)}:
  +x = F.wshr(8n, 32n, a)
  +w = Tab.widen(b)
  %Equal.sym(Word(32n), F.wshr(8n, 32n, Word.xor(32n, a, w)), Word.xor(32n, x, F.wshr(8n, 32n, w)), shifts_xor(8n, a, w)) : {_ == x : Word(32n)}
  %Equal.sym(Word(32n), F.wshr(8n, 32n, w), Word.zero(32n), byte_shr(b)) : {Word.xor(32n, x, _) == x : Word(32n)}
  Lin.word_xor0(32n, x)

def byte(+crc: U32, +value: Word(8n)) -> {H.crc.byte(crc, U32{Tab.widen(value)}) == Ref.byte(crc, U32{Tab.widen(value)}) : U32}:
  match crc:
    case U32{+a}:
      +w : U32 = U32{Word.xor(32n, a, Tab.widen(value))}
      %high(a, value) : {U32.xor(H.crc.tab(U32.and(w, 255)), U32{_}) == U32{Ref.advance(8n, Ref.word(w))} : U32}
      byte_update(w)

def remove_byte(+later: Nat, +lo: Word(8n), +hi: Word(24n)) ->
    {U32{Ref.advance(Nat.add(8n, later), Tab.cat(8n, lo, hi))} ==
      U32.xor(Tab.expected(Nat.add(8n, later), lo), U32{Ref.advance(later, Ref.word(U32.shrn(U32{Tab.cat(8n, lo, hi)}, 8n)))}) : U32}:
  +a = Tab.widen(lo)
  +z = Tab.cat(8n, Word.zero(8n), hi)
  +k = Nat.add(8n, later)
  +w : U32 = U32{Tab.cat(8n, lo, hi)}
  %split(8n, lo, hi) :
    {U32{Ref.advance(k, _)} == U32.xor(Tab.expected(k, lo), U32{Ref.advance(later, Ref.word(U32.shrn(w, 8n)))}) : U32}
  %Equal.sym(Word(32n), Ref.advance(k, Word.xor(32n, a, z)), Word.xor(32n, Ref.advance(k, a), Ref.advance(k, z)), Lin.advance_xor(k, a, z)) :
    {U32{_} == U32.xor(Tab.expected(k, lo), U32{Ref.advance(later, Ref.word(U32.shrn(w, 8n)))}) : U32}
  +next = U32.shrn(w, 8n)
  +z8 : U32 = U32{Ref.advance(8n, z)}
  Equal.cong(Word(32n), U32, t => U32{Word.xor(32n, Ref.advance(k, a), t)},
    Ref.advance(k, z), Ref.advance(later, Ref.word(next)),
    Equal.trans(Word(32n), Ref.advance(k, z), Ref.advance(later, Ref.advance(8n, z)), Ref.advance(later, Ref.word(next)),
      Lin.advance_add(8n, later, z),
      Equal.cong(U32, Word(32n), t => Ref.advance(later, Ref.word(t)), z8, next, Equal.sym(U32, next, z8, shifted(lo, hi)))))

def low_byte(w: U32) -> Word(8n):
  match w:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, hi}}}}}}}}}:
      WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}

def low_byte_mask(w: U32) -> {U32.and(w, 255) == U32{Tab.widen(low_byte(w))} : U32}:
  match w:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, hi}}}}}}}}}:
      stripe(WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}, hi)

def unfold_byte(+later: Nat, w: U32) ->
    {U32{Ref.advance(Nat.add(8n, later), Ref.word(w))} ==
      U32.xor(Tab.expected(Nat.add(8n, later), low_byte(w)), U32{Ref.advance(later, Ref.word(U32.shrn(w, 8n)))}) : U32}:
  match w:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, hi}}}}}}}}}:
      remove_byte(later, WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}, hi)
