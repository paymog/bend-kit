import Base
import ./int.bend as Int
import ./word-model.bend as M
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# A word of 1+n bits as its top (sign) bit s and the value l of its low n bits:
# its unsigned value is s*2^n + l and its signed rank is (not s)*2^n + l.
def top(n: Nat, w: Word(1n+n)) -> Bool:
  match n w:
    case 0n WCon{b, WNil{}}:
      b
    case 1n+p WCon{h, t}:
      top(p, t)

def low(n: Nat, w: Word(1n+n)) -> Nat:
  match n w:
    case 0n WCon{b, WNil{}}:
      0n
    case 1n+p WCon{h, t}:
      L.bit(h, low(p, t))

def low_lt(n: Nat, w: Word(1n+n)) -> N.lt(low(n, w), L.pow2(n)):
  match n w:
    case 0n WCon{b, WNil{}}:
      {==}
    case 1n+ +p WCon{h, +t}:
      L.bit_lt_double(h, low(p, t), L.pow2(p), low_lt(p, t))

# Moving one bit below the split doubles the weight of the top bit.
def split_step(h: Bool, +s: Bool, +k: Nat, +l: Nat, +x: Nat,
  e: {x == Nat.add(L.scale(s, k), l) : Nat}) ->
  {L.bit(h, x) == Nat.add(L.scale(s, Nat.double(k)), L.bit(h, l)) : Nat}:
  %Equal.sym(Nat, x, Nat.add(L.scale(s, k), l), e) :
    {L.bit(h, _) == Nat.add(L.scale(s, Nat.double(k)), L.bit(h, l)) : Nat}
  %L.scale_double(s, k) : {L.bit(h, Nat.add(L.scale(s, k), l)) == Nat.add(_, L.bit(h, l)) : Nat}
  Equal.sym(Nat, Nat.add(Nat.double(L.scale(s, k)), L.bit(h, l)), L.bit(h, Nat.add(L.scale(s, k), l)),
    L.double_add_bit(h, L.scale(s, k), l))

def value_split(+n: Nat, +w: Word(1n+n)) ->
  {Word.to_nat(1n+n, w) == Nat.add(L.scale(top(n, w), L.pow2(n)), low(n, w)) : Nat}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      {==}
    case 1n+ +p WCon{+h, +t}:
      Equal.trans(Nat, Word.to_nat(1n+(1n+p), WCon{h, t}), L.bit(h, Word.to_nat(1n+p, t)),
        Nat.add(L.scale(top(p, t), Nat.double(L.pow2(p))), L.bit(h, low(p, t))),
        Equal.sym(Nat, L.bit(h, Word.to_nat(1n+p, t)), Word.to_nat(1n+(1n+p), WCon{h, t}), L.to_nat_con(1n+p, h, t)),
        split_step(h, top(p, t), L.pow2(p), low(p, t), Word.to_nat(1n+p, t), value_split(p, t)))

def msb_top(+n: Nat, b: Bool, w: Word(1n+n)) -> {M.Int.msb.go(1n+n, b, w) == top(n, w) : Bool}:
  match n w:
    case 0n WCon{h, WNil{}}:
      {==}
    case 1n+ +p WCon{h, t}:
      msb_top(p, h, t)

# The top bit of s*h + l with l < h is s.
def sign_of(s: Bool, +h: Nat, +l: Nat, hl: N.lt(l, h)) -> {Nat.is_le(h, Nat.add(L.scale(s, h), l)) == s : Bool}:
  match s:
    case True{}:
      N.le_add_right(h, l)
    case False{}:
      N.not_le_of_lt(l, h, hl)

# The sign bit of a value equal to t.
def sign_at(+s: Bool, +h: Nat, +l: Nat, +t: Nat, hl: N.lt(l, h), e: {Nat.add(L.scale(s, h), l) == t : Nat}) ->
  {Nat.is_le(h, t) == s : Bool}:
  %e : {Nat.is_le(h, _) == s : Bool}
  sign_of(s, h, l, hl)

# The word whose only set bit is the top one: I32's MIN.
def topword(n: Nat) -> Word(1n+n):
  match n:
    case 0n:
      WCon{True{}, WNil{}}
    case 1n+p:
      WCon{False{}, topword(p)}

def ge_fin(c: Cmp, h: Bool) -> {Cmp.is_ge(Word.cmp.fin(h, False{}, c)) == Cmp.is_ge(c) : Bool}:
  match c h:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case EQ{} True{}:
      {==}
    case GT{} _:
      {==}

def ge_top(+n: Nat, w: Word(1n+n)) -> {Cmp.is_ge(Word.cmp(1n+n, w, topword(n))) == top(n, w) : Bool}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      {==}
    case 1n+ +p WCon{h, +t}:
      Equal.trans(Bool, Cmp.is_ge(Word.cmp(1n+(1n+p), WCon{h, t}, topword(1n+p))),
        Cmp.is_ge(Word.cmp(1n+p, t, topword(p))), top(p, t),
        ge_fin(Word.cmp(1n+p, t, topword(p)), h), ge_top(p, t))
