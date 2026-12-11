import Base
import bend-kit-hash@0.3.2.4/hash.bend as H
import ../bits/field-proof.bend as F
import ./crc-reference.bend as Ref
import ./crc-linear-proof.bend as Lin
import ./crc-byte-proof.bend as Byte
import ./crc-table-proof.bend as Tab

def xor_assoc(+a: U32, +b: U32, +c: U32) -> {U32.xor(U32.xor(a, b), c) == U32.xor(a, U32.xor(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, Word.xor(32n, x, y), z), Word.xor(32n, x, Word.xor(32n, y, z)), Lin.assoc(32n, x, y, z))

def xor_zero(x: U32) -> {U32.xor(x, 0) == x : U32}:
  match x:
    case U32{+w}: Equal.cong(Word(32n), U32, t => U32{t}, Word.xor(32n, w, Word.zero(32n)), w, Lin.word_xor0(32n, w))

def low_full(n: Nat, w: Word(n)) -> {F.low(n, n, w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, +t}:
          %low_full(p, t) : {WCon{b, F.low(p, p, t)} == WCon{b, _} : Word(1n+p)}
          {==}

def top_mask(w: U32) -> {U32.and(U32.shrn(w, 24n), 255) == U32.shrn(w, 24n) : U32}:
  match w:
    case U32{+t}:
      +hi = F.wshr(24n, 32n, t)
      %Equal.sym(U32, U32.and(U32.shrn(U32{t}, 24n), 255), U32{F.low(32n, 8n, hi)}, F.and_mask_word(U32.shrn(U32{t}, 24n), 8)) : {_ == U32{hi} : U32}
      %Equal.sym(Word(32n), F.low(32n, 8n, hi), F.wshr(24n, 32n, F.low(32n, 32n, t)), F.low_wshr(24n, 32n, 8n, t)) : {U32{_} == U32{hi} : U32}
      %low_full(32n, t) : {U32{F.wshr(24n, 32n, F.low(32n, 32n, t))} == U32{F.wshr(24n, 32n, _)} : U32}
      {==}

def shr_all(w: U32) -> {U32.shrn(U32.shrn(w, 24n), 8n) == 0 : U32}:
  match w:
    case U32{+t}:
      Equal.cong(Word(32n), U32, x => U32{x}, F.wshr(32n, 32n, t), Word.zero(32n), F.wshr_large(32n, 32n, t, {==}))

def run(+n: Nat, w: U32) -> U32:
  U32{Ref.advance(n, Ref.word(w))}

def zerorun(+n: Nat) -> {run(n, 0) == 0 : U32}:
  Equal.cong(Word(32n), U32, x => U32{x}, Ref.advance(n, Word.zero(32n)), Word.zero(32n), Lin.advance_zero(n))

def term(+n: Nat, w: U32) -> U32:
  Tab.expected(n, Byte.low_byte(w))

def expand(+k: Nat, +w: U32) ->
    {run(Nat.add(32n, k), w) ==
      U32.xor(U32.xor(U32.xor(term(Nat.add(32n, k), w), term(Nat.add(24n, k), U32.shrn(w, 8n))), term(Nat.add(16n, k), U32.shrn(w, 16n))), term(Nat.add(8n, k), U32.shrn(w, 24n))) : U32}:
  +s = U32.shrn(w, 8n)
  +t = U32.shrn(w, 16n)
  +u = U32.shrn(w, 24n)
  +a = term(Nat.add(32n, k), w)
  +b = term(Nat.add(24n, k), s)
  +c = term(Nat.add(16n, k), t)
  +d = term(Nat.add(8n, k), u)
  +out = U32.xor(U32.xor(U32.xor(a, b), c), d)
  %Equal.sym(U32, run(Nat.add(32n, k), w), U32.xor(a, run(Nat.add(24n, k), s)), Byte.unfold_byte(Nat.add(24n, k), w)) : {_ == out : U32}
  %Equal.sym(U32, run(Nat.add(24n, k), s), U32.xor(b, run(Nat.add(16n, k), t)), Byte.unfold_byte(Nat.add(16n, k), s)) : {U32.xor(a, _) == out : U32}
  %Equal.sym(U32, run(Nat.add(16n, k), t), U32.xor(c, run(Nat.add(8n, k), u)), Byte.unfold_byte(Nat.add(8n, k), t)) : {U32.xor(a, U32.xor(b, _)) == out : U32}
  %Equal.sym(U32, run(Nat.add(8n, k), u), U32.xor(d, run(k, U32.shrn(u, 8n))), Byte.unfold_byte(k, u)) : {U32.xor(a, U32.xor(b, U32.xor(c, _))) == out : U32}
  %Equal.sym(U32, U32.shrn(u, 8n), 0, shr_all(w)) : {U32.xor(a, U32.xor(b, U32.xor(c, U32.xor(d, run(k, _))))) == out : U32}
  %Equal.sym(U32, run(k, 0), 0, zerorun(k)) : {U32.xor(a, U32.xor(b, U32.xor(c, U32.xor(d, _)))) == out : U32}
  %Equal.sym(U32, U32.xor(d, 0), d, xor_zero(d)) : {U32.xor(a, U32.xor(b, U32.xor(c, _))) == out : U32}
  %xor_assoc(a, b, U32.xor(c, d)) : {_ == out : U32}
  Equal.sym(U32, out, U32.xor(U32.xor(a, b), U32.xor(c, d)), xor_assoc(U32.xor(a, b), c, d))

def four(+a: U32, +b: U32, +c: U32, +d: U32) -> U32:
  U32.xor(U32.xor(U32.xor(a, b), c), d)

def packed(~a: @+i: U32 -> U32, ~b: @+i: U32 -> U32, ~c: @+i: U32 -> U32, ~d: @+i: U32 -> U32, +w: U32) -> U32:
  four(a(U32.and(w, 255)), b(U32.and(U32.shrn(w, 8n), 255)), c(U32.and(U32.shrn(w, 16n), 255)), d(U32.shrn(w, 24n)))

def Lookup(~tab: @+i: U32 -> U32, +k: Nat, +w: U32) -> Type:
  {tab(U32{Tab.widen(Byte.low_byte(w))}) == term(k, w) : U32}

def lane(~a: @+i: U32 -> U32, ~b: @+i: U32 -> U32, ~c: @+i: U32 -> U32, ~d: @+i: U32 -> U32, +k: Nat, +w: U32,
    e0: Lookup(~a, Nat.add(32n, k), w), e1: Lookup(~b, Nat.add(24n, k), U32.shrn(w, 8n)),
    e2: Lookup(~c, Nat.add(16n, k), U32.shrn(w, 16n)), e3: Lookup(~d, Nat.add(8n, k), U32.shrn(w, 24n))) ->
    {run(Nat.add(32n, k), w) == packed(~a, ~b, ~c, ~d, w) : U32}:
  +s = U32.shrn(w, 8n)
  +t = U32.shrn(w, 16n)
  +u = U32.shrn(w, 24n)
  +p = a(U32.and(w, 255))
  +q = b(U32.and(s, 255))
  +r = c(U32.and(t, 255))
  +z : U32 = U32{Tab.widen(Byte.low_byte(u))}
  +goal = run(Nat.add(32n, k), w)
  %top_mask(w) : {goal == four(p, q, r, d(_)) : U32}
  %Equal.sym(U32, U32.and(u, 255), z, Byte.low_byte_mask(u)) : {goal == four(p, q, r, d(_)) : U32}
  %Equal.sym(U32, d(z), term(Nat.add(8n, k), u), e3) : {goal == four(p, q, r, _) : U32}
  +last = term(Nat.add(8n, k), u)
  %Equal.sym(U32, U32.and(t, 255), U32{Tab.widen(Byte.low_byte(t))}, Byte.low_byte_mask(t)) : {goal == four(p, q, c(_), last) : U32}
  %Equal.sym(U32, c(U32{Tab.widen(Byte.low_byte(t))}), term(Nat.add(16n, k), t), e2) : {goal == four(p, q, _, last) : U32}
  +third = term(Nat.add(16n, k), t)
  %Equal.sym(U32, U32.and(s, 255), U32{Tab.widen(Byte.low_byte(s))}, Byte.low_byte_mask(s)) : {goal == four(p, b(_), third, last) : U32}
  %Equal.sym(U32, b(U32{Tab.widen(Byte.low_byte(s))}), term(Nat.add(24n, k), s), e1) : {goal == four(p, _, third, last) : U32}
  +second = term(Nat.add(24n, k), s)
  %Equal.sym(U32, U32.and(w, 255), U32{Tab.widen(Byte.low_byte(w))}, Byte.low_byte_mask(w)) : {goal == four(a(_), second, third, last) : U32}
  %Equal.sym(U32, a(U32{Tab.widen(Byte.low_byte(w))}), term(Nat.add(32n, k), w), e0) : {goal == four(_, second, third, last) : U32}
  expand(k, w)

def at0(+w: U32) -> {run(32n, w) == packed(~H.crc.tab3, ~H.crc.tab2, ~H.crc.tab1, ~H.crc.tab, w) : U32}:
  lane(~H.crc.tab3, ~H.crc.tab2, ~H.crc.tab1, ~H.crc.tab, 0n, w,
    Tab.tab3(Byte.low_byte(w)), Tab.tab2(Byte.low_byte(U32.shrn(w, 8n))), Tab.tab1(Byte.low_byte(U32.shrn(w, 16n))), Tab.first(Byte.low_byte(U32.shrn(w, 24n))))

def at32(+w: U32) -> {run(64n, w) == packed(~H.crc.tab7, ~H.crc.tab6, ~H.crc.tab5, ~H.crc.tab4, w) : U32}:
  lane(~H.crc.tab7, ~H.crc.tab6, ~H.crc.tab5, ~H.crc.tab4, 32n, w,
    Tab.tab7(Byte.low_byte(w)), Tab.tab6(Byte.low_byte(U32.shrn(w, 8n))), Tab.tab5(Byte.low_byte(U32.shrn(w, 16n))), Tab.tab4(Byte.low_byte(U32.shrn(w, 24n))))

def at64(+w: U32) ->
    {run(96n, w) == packed(~(+i => H.crc.tab11(i)), ~(+i => H.crc.tab10(i)), ~(+i => H.crc.tab9(i)), ~(+i => H.crc.tab8(i)), w) : U32}:
  lane(~(+i => H.crc.tab11(i)), ~(+i => H.crc.tab10(i)), ~(+i => H.crc.tab9(i)), ~(+i => H.crc.tab8(i)), 64n, w,
    Tab.tab11(Byte.low_byte(w)), Tab.tab10(Byte.low_byte(U32.shrn(w, 8n))), Tab.tab9(Byte.low_byte(U32.shrn(w, 16n))), Tab.tab8(Byte.low_byte(U32.shrn(w, 24n))))

def at96(+w: U32) ->
    {run(128n, w) == packed(~(+i => H.crc.tab15(i)), ~(+i => H.crc.tab14(i)), ~(+i => H.crc.tab13(i)), ~(+i => H.crc.tab12(i)), w) : U32}:
  lane(~(+i => H.crc.tab15(i)), ~(+i => H.crc.tab14(i)), ~(+i => H.crc.tab13(i)), ~(+i => H.crc.tab12(i)), 96n, w,
    Tab.tab15(Byte.low_byte(w)), Tab.tab14(Byte.low_byte(U32.shrn(w, 8n))), Tab.tab13(Byte.low_byte(U32.shrn(w, 16n))), Tab.tab12(Byte.low_byte(U32.shrn(w, 24n))))
