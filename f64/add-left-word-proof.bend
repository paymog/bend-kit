import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./trunc-proof.bend as T
import ../bits/huff-reverse-proof.bend as Low
import ../bytes/append-proof.bend as Eq
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

import ../bits/field-proof.bend as Field
# The carried residue becomes the new low bit, below the guard bit.
def bit_one(+x: Bool,+tail: Word(31n)) -> {Low.low_bit(U32.or(U32{WCon{x,tail}},1)) == True{} : Bool}:
  match x:
    case False{}: Equal.cong(U32,Bool,t => U32.is_eq(t,1),U32.and(U32.or(U32{WCon{False{},tail}},1),1),1,Low.low_word(True{},Word.or(31n,tail,Word.zero(31n))))
    case True{}: Equal.cong(U32,Bool,t => U32.is_eq(t,1),U32.and(U32.or(U32{WCon{True{},tail}},1),1),1,Low.low_word(True{},Word.or(31n,tail,Word.zero(31n))))

def low_one(w: U32) -> {Low.low_bit(U32.or(w,1)) == True{} : Bool}:
  match w:
    case U32{WCon{x,tail}}: bit_one(x,tail)

def nonzero_at(zero: Bool,+v: U32,one: {Low.low_bit(v) == True{} : Bool},flag: {U32.is_zero(v) == zero : Bool}) -> {U32.is_zero(v) == False{} : Bool}:
  match zero:
    case False{}: flag
    case True{}:
      +eq = Eq.u32_eq_true(v,0,flag)
      Empty.absurd({U32.is_zero(v) == False{} : Bool},T.false_true(Equal.trans(Bool,False{},Low.low_bit(v),True{},
        Equal.cong(U32,Bool,Low.low_bit,0,v,Equal.sym(U32,v,0,eq)),one)))

def or_true(x: Bool) -> {Bool.or(x,True{}) == True{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def guard_at(sticky: Bool,+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,+d: U32,flag: {U32.is_zero(U32.or(d,1)) == False{} : Bool}) ->
    {F.round.go(s,e,F.W4{a,b,c,d},True{}) == F.round.go(s,e,F.W4{a,b,c,U32.or(d,1)},sticky) : F.F64}:
  match sticky:
    case True{}: {==}
    case False{}:
      +v = Bool.not(U32.is_zero(U32.and(c,2147483647)))
      +hi = U32.is_ge(c,2147483648)
      +parity = U32.is_eq(U32.and(b,1),1)
      +lo = U32.is_zero(U32.or(d,1))
      +same : {Bool.and(hi,Bool.or(v,Bool.or(Bool.not(lo),parity))) == hi : Bool} =
        (%Equal.sym(Bool,lo,False{},flag) : {Bool.and(hi,Bool.or(v,Bool.or(Bool.not(_),parity))) == hi : Bool};
         %Equal.sym(Bool,Bool.or(v,True{}),True{},or_true(v)) : {Bool.and(hi,_) == hi : Bool}; Field.and_true(hi))
      Equal.cong(Bool,F.F64,u => F.round.up(u,s,e,U32.and(a,2097151),b),F.round.should(c,d,b,True{}),F.round.should(c,U32.or(d,1),b,False{}),
        Equal.trans(Bool,F.round.should(c,d,b,True{}),hi,F.round.should(c,U32.or(d,1),b,False{}),Field.and_true(hi),
          Equal.sym(Bool,F.round.should(c,U32.or(d,1),b,False{}),hi,same)))

def round(+s: U32,+e: U32,w: F.W4,sticky: Bool) -> {F.round.go(s,e,w,True{}) == F.round.go(s,e,F.W4.set0(w),sticky) : F.F64}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      +v = U32.or(d,1)
      guard_at(sticky,s,e,a,b,c,d,nonzero_at(U32.is_zero(v),v,low_one(d),{==}))

def shift_one(w: F.W4) -> {F.W4.shl(w,1) == F.W4.shl1(w) : F.W4}:
  match w:
    case F.W4{a,b,c,d}: {==}

def rank(b: Bool,+base: Nat,+w: F.W4,word: {L.pow2(32n) == base : Nat},clear: {W.top_u32(W.high_word(w)) == False{} : Bool}) ->
    {W.rank(W.append_bit(b,w),base) == L.bit(b,W.rank(w,base)) : Nat}:
  W.append_exact(w,b,base,word,clear)
