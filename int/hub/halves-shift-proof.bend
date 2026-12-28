# Generated from int/halves-shift-proof.bend by python3 scripts/gen-int-hub-proof.py.
import Base
import bend-kit-int@0.3.0.0/int.bend as New
import ../word-model.bend as M
import ./append-proof.bend as A
import ./halves-proof.bend as H
import ../sign-bit-proof.bend as Bits
import ../../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Shifts by one bit, the sign bit, and the value of two halves.
def or_zero(n: Nat, w: Word(n)) -> {Word.or(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{False{}, +t}:
      A.con(p, False{}, Word.or(p, t, Word.zero(p)), t, or_zero(p, t))
    case 1n+ +p WCon{True{}, +t}:
      A.con(p, True{}, Word.or(p, t, Word.zero(p)), t, or_zero(p, t))

def shl_or(c: Bool, x: Word(32n)) -> {U32{Word.shl.put(32n, c, x)} == U32.or(U32.shl(U32{x}), New.W64.bit(c)) : U32}:
  match c x:
    case False{} WCon{+b, +t}:
      Equal.sym(U32, U32.or(U32.shl(U32{WCon{b, t}}), 0), U32{WCon{False{}, Word.shl.put(31n, b, t)}},
        Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, WCon{False{}, Word.shl.put(31n, b, t)}, Word.zero(32n)),
          WCon{False{}, Word.shl.put(31n, b, t)}, or_zero(32n, WCon{False{}, Word.shl.put(31n, b, t)})))
    case True{} WCon{+b, +t}:
      Equal.sym(U32, U32.or(U32.shl(U32{WCon{b, t}}), 1), U32{WCon{True{}, Word.shl.put(31n, b, t)}},
        Equal.cong(Word(31n), U32, w => U32{WCon{True{}, w}}, Word.or(31n, Word.shl.put(31n, b, t), Word.zero(31n)),
          Word.shl.put(31n, b, t), or_zero(31n, Word.shl.put(31n, b, t))))

def top_carry(n: Nat, c: Bool, w: Word(1n+n)) -> {Bits.top(n, w) == L.shl_carry(1n+n, c, w) : Bool}:
  match n w:
    case 0n WCon{b, WNil{}}:
      {==}
    case 1n+p WCon{b, t}:
      top_carry(p, b, t)

def high_bit(+c: Bool, +x: Word(32n)) -> {L.shl_carry(32n, c, x) == U32.is_ge(U32{x}, 2147483648) : Bool}:
  Equal.sym(Bool, U32.is_ge(U32{x}, 2147483648), L.shl_carry(32n, c, x),
    Equal.trans(Bool, U32.is_ge(U32{x}, 2147483648), Bits.top(31n, x), L.shl_carry(32n, c, x), Bits.ge_top(31n, x), top_carry(31n, c, x)))

def ref_shl_put(+c: Bool, w: New.W64) -> {H.word(New.W64.shl.put(c, w)) == Word.shl.put(64n, c, H.word(w)) : Word(64n)}:
  match w:
    case New.W64{U32{+h}, U32{+l}}:
      +rhs = A.append(32n, 32n, Word.shl.put(32n, c, l), Word.shl.put(32n, L.shl_carry(32n, c, l), h))
      %Equal.sym(Word(64n), Word.shl.put(64n, c, A.append(32n, 32n, l, h)), rhs, A.shl_put(32n, 32n, c, l, h)) :
        {H.word(New.W64.shl.put(c, New.W64{U32{h}, U32{l}})) == _ : Word(64n)}
      %high_bit(c, l) :
        {H.word(New.W64{U32.or(U32.shl(U32{h}), New.W64.bit(_)), U32.or(U32.shl(U32{l}), New.W64.bit(c))}) == rhs : Word(64n)}
      %shl_or(L.shl_carry(32n, c, l), h) :
        {H.word(New.W64{_, U32.or(U32.shl(U32{l}), New.W64.bit(c))}) == rhs : Word(64n)}
      %shl_or(c, l) : {H.word(New.W64{U32{Word.shl.put(32n, L.shl_carry(32n, c, l), h)}, _}) == rhs : Word(64n)}
      {==}

# The top bit of an append is the top bit of its high word.
def msb_append(k: Nat, +m: Nat, +b: Bool, a: Word(k), +c: Word(1n+m)) ->
  {M.Int.msb.go(Nat.add(k, 1n+m), b, A.append(k, 1n+m, a, c)) == Bits.top(m, c) : Bool}:
  match k a:
    case 0n WNil{}:
      Bits.msb_top(m, b, c)
    case 1n+ +p WCon{+x, +t}:
      msb_append(p, m, x, t, c)

def ref_msb(w: New.W64) -> {New.W64.msb(w) == M.Int.msb(64n, H.word(w)) : Bool}:
  match w:
    case New.W64{U32{+h}, U32{+l}}:
      Equal.trans(Bool, U32.is_ge(U32{h}, 2147483648), Bits.top(31n, h), M.Int.msb(64n, A.append(32n, 32n, l, h)), Bits.ge_top(31n, h),
        Equal.sym(Bool, M.Int.msb(64n, A.append(32n, 32n, l, h)), Bits.top(31n, h), msb_append(32n, 31n, False{}, l, h)))

def msb_carry(+c: Bool, +w: New.W64) -> {New.W64.msb(w) == L.shl_carry(64n, c, H.word(w)) : Bool}:
  Equal.trans(Bool, New.W64.msb(w), M.Int.msb(64n, H.word(w)), L.shl_carry(64n, c, H.word(w)), ref_msb(w),
    Equal.trans(Bool, M.Int.msb(64n, H.word(w)), Bits.top(63n, H.word(w)), L.shl_carry(64n, c, H.word(w)),
      Bits.msb_top(63n, False{}, H.word(w)), top_carry(63n, c, H.word(w))))

# Right shift
# -----------

def and_zero(n: Nat, w: Word(n)) -> {Word.zero(n) == Word.and(n, w, Word.zero(n)) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{False{}, +t}:
      A.con(p, False{}, Word.zero(p), Word.and(p, t, Word.zero(p)), and_zero(p, t))
    case 1n+ +p WCon{True{}, +t}:
      A.con(p, False{}, Word.zero(p), Word.and(p, t, Word.zero(p)), and_zero(p, t))

def odd_bit(b: Bool, +t: Word(31n)) -> {New.W64.odd(U32{WCon{b, t}}) == b : Bool}:
  match b:
    case False{}:
      %and_zero(31n, t) : {U32.is_eq(U32{WCon{False{}, _}}, 1) == False{} : Bool}
      {==}
    case True{}:
      %and_zero(31n, t) : {U32.is_eq(U32{WCon{True{}, _}}, 1) == True{} : Bool}
      {==}

def pad_false(n: Nat, w: Word(n)) -> {Word.shr.pad(n, w) == A.pad(n, False{}, w) : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+x, +t}:
      A.con(1n+p, x, Word.shr.pad(p, t), A.pad(p, False{}, t), pad_false(p, t))

def pad_or(n: Nat, +c: Bool, w: Word(n)) -> {A.pad(n, c, w) == Word.or(1n+n, Word.shr.pad(n, w), A.pad(n, c, Word.zero(n))) : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{False{}, +t}:
      A.con(1n+p, False{}, A.pad(p, c, t), Word.or(1n+p, Word.shr.pad(p, t), A.pad(p, c, Word.zero(p))), pad_or(p, c, t))
    case 1n+ +p WCon{True{}, +t}:
      A.con(1n+p, True{}, A.pad(p, c, t), Word.or(1n+p, Word.shr.pad(p, t), A.pad(p, c, Word.zero(p))), pad_or(p, c, t))

def shr_or(c: Bool, +b: Bool, +t: Word(31n)) -> {U32{A.pad(31n, c, t)} == U32.or(U32.shr(U32{WCon{b, t}}), New.W64.top(c)) : U32}:
  match c:
    case False{}:
      Equal.cong(Word(32n), U32, w => U32{w}, A.pad(31n, False{}, t), Word.or(32n, Word.shr.pad(31n, t), A.pad(31n, False{}, Word.zero(31n))),
        pad_or(31n, False{}, t))
    case True{}:
      Equal.cong(Word(32n), U32, w => U32{w}, A.pad(31n, True{}, t), Word.or(32n, Word.shr.pad(31n, t), A.pad(31n, True{}, Word.zero(31n))),
        pad_or(31n, True{}, t))

# w without its lowest bit, and c on top.
def half(c: Bool, w: Word(64n)) -> Word(64n):
  match w:
    case WCon{b, t}:
      A.pad(63n, c, t)

def ref_shr_put(+c: Bool, w: New.W64) -> {H.word(New.W64.shr.put(c, w)) == half(c, H.word(w)) : Word(64n)}:
  match w:
    case New.W64{U32{WCon{+h, +u}}, U32{WCon{+l, +t}}}:
      +rhs = A.append(32n, 32n, A.pad(31n, h, t), A.pad(31n, c, u))
      %Equal.sym(Word(64n), A.pad(63n, c, A.append(31n, 32n, t, WCon{h, u})), rhs, A.shr_pad(31n, 31n, c, t, h, u)) :
        {H.word(New.W64.shr.put(c, New.W64{U32{WCon{h, u}}, U32{WCon{l, t}}})) == _ : Word(64n)}
      %Equal.sym(Bool, New.W64.odd(U32{WCon{h, u}}), h, odd_bit(h, u)) :
        {H.word(New.W64{U32.or(U32.shr(U32{WCon{h, u}}), New.W64.top(c)), U32.or(U32.shr(U32{WCon{l, t}}), New.W64.top(_))}) == rhs : Word(64n)}
      %shr_or(c, h, u) :
        {H.word(New.W64{_, U32.or(U32.shr(U32{WCon{l, t}}), New.W64.top(h))}) == rhs : Word(64n)}
      %shr_or(h, l, t) : {H.word(New.W64{U32{A.pad(31n, c, u)}, _}) == rhs : Word(64n)}
      {==}

def head(w: Word(64n)) -> Bool:
  match w:
    case WCon{b, t}:
      b

def ref_low(w: New.W64) -> {New.W64.low(w) == head(H.word(w)) : Bool}:
  match w:
    case New.W64{U32{h}, U32{WCon{+l, +t}}}:
      odd_bit(l, t)

# Values
# ------

def bit_low(h: Bool, +a: Nat, +b: Nat) -> {L.bit(h, Nat.add(a, b)) == Nat.add(L.bit(h, a), Nat.double(b)) : Nat}:
  match h:
    case False{}:
      N.double_add(a, b)
    case True{}:
      Equal.cong(Nat, Nat, v => 1n+v, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), N.double_add(a, b))

def append_nat(k: Nat, +m: Nat, a: Word(k), +b: Word(m)) ->
  {Word.to_nat(Nat.add(k, m), A.append(k, m, a, b)) == Nat.add(Word.to_nat(k, a), New.W64.scale(k, Word.to_nat(m, b))) : Nat}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+h, +t}:
      %L.to_nat_con(Nat.add(p, m), h, A.append(p, m, t, b)) :
        {_ == Nat.add(Word.to_nat(1n+p, WCon{h, t}), Nat.double(New.W64.scale(p, Word.to_nat(m, b)))) : Nat}
      %L.to_nat_con(p, h, t) :
        {L.bit(h, Word.to_nat(Nat.add(p, m), A.append(p, m, t, b))) == Nat.add(_, Nat.double(New.W64.scale(p, Word.to_nat(m, b)))) : Nat}
      %Equal.sym(Nat, Word.to_nat(Nat.add(p, m), A.append(p, m, t, b)), Nat.add(Word.to_nat(p, t), New.W64.scale(p, Word.to_nat(m, b))),
        append_nat(p, m, t, b)) :
        {L.bit(h, _) == Nat.add(L.bit(h, Word.to_nat(p, t)), Nat.double(New.W64.scale(p, Word.to_nat(m, b)))) : Nat}
      bit_low(h, Word.to_nat(p, t), New.W64.scale(p, Word.to_nat(m, b)))

def ref_to_nat(w: New.W64) -> {New.W64.to_nat(w) == Word.to_nat(64n, H.word(w)) : Nat}:
  match w:
    case New.W64{U32{+h}, U32{+l}}:
      Equal.sym(Nat, Word.to_nat(64n, A.append(32n, 32n, l, h)), Nat.add(Word.to_nat(32n, l), New.W64.scale(32n, Word.to_nat(32n, h))),
        append_nat(32n, 32n, l, h))
