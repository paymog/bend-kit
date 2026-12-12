import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-right-bits-proof.bend as Bits
import ./decimal-quotient-word-proof.bend as Q
import ./round-remainder-proof.bend as Remainder
import ./div-restoring-proof.bend as Restoring
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def hi(+h: U32) -> U32: U32.shrn(h,1n)
def lo(+h: U32,+l: U32) -> U32: Bits.join(1n,31n,h,l)
def guard_word(+l: U32) -> U32: U32.shln(U32.and(l,1),31n)

type Guard<-w: U32> is Data:
  Guard{+bit: Bool,guard: {guard_word(w) == U32.shln(F.u01(bit),31n) : U32},rank: {Bits.low(1n,w) == L.scale(bit,1n) : Nat}}

def guard_at(b: Bool,+tail: Word(31n)) -> Guard<U32{WCon{b,tail}}>:
  match b:
    case False{}:
      +w : U32 = U32{WCon{False{},tail}}
      Guard{False{},Equal.cong(U32,U32,z => U32.shln(z,31n),U32.and(w,1),0,Field.and_mask_word(w,1)),
        Equal.sym(Nat,0n,Bits.low(1n,w),L.word_zero_nat(32n))}
    case True{}:
      +w : U32 = U32{WCon{True{},tail}}
      Guard{True{},Equal.cong(U32,U32,z => U32.shln(z,31n),U32.and(w,1),1,Field.and_mask_word(w,1)),
        Equal.cong(Nat,Nat,t => 1n+Nat.double(t),Word.to_nat(31n,Word.zero(31n)),0n,L.word_zero_nat(31n))}

def guard(l: U32) -> Guard<l>:
  match l:
    case U32{WCon{b,t}}: guard_at(b,t)

def split(+base: Nat,+h: U32,+l: U32,+factor: {Nat.mul(L.pow2(31n),L.pow2(1n)) == base : Nat}) ->
    {Q.push(2n,W.rank(base,F.W2{hi(h),lo(h,l)}),Bits.low(1n,l)) == W.rank(base,F.W2{h,l}) : Nat}:
  Bits.step(1n,31n,base,U32.to_nat(hi(h)),U32.to_nat(h),h,l,{==},factor,Bits.first(1n,h))

def choose(guard: Bool,+sticky: Bool,+odd: Bool) -> Bool:
  match guard:
    case False{}: False{}
    case True{}: Bool.or(sticky,odd)

def decision(bit: Bool,+sl: U32,+sticky: Bool) ->
    {F.round.should(U32.shln(F.u01(bit),31n),0,sl,sticky) == choose(bit,sticky,Nat.is_eq(Nat.mod(U32.to_nat(sl),2n),1n)) : Bool}:
  match bit:
    case False{}: {==}
    case True{}:
      match sticky:
        case False{}: Remainder.masked_odd(sl)
        case True{}: {==}

def sticky(+base: Nat,+r: F.W2,pos: N.lt(0n,base)) -> {F.W2.nz(r) == Nat.is_lt(0n,W.rank(base,r)) : Bool}:
  Restoring.sticky(base,r,pos)
