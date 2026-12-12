import Base
import ./f64.bend as F
import ./decimal-reader-left-head-proof.bend as Head
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-quotient-word-proof.bend as W
import ./decimal-nearest-proof.bend as Near
import ./decimal-limb-proof.bend as Big
import ./decimal-pack-limbs-proof.bend as Pack
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def low(+base: Nat,w: F.W4,one: N.le(1n,base),+fit: N.lt(W.rank(w,base),Nat.mul(base,base))) ->
    {Near.rank(base,F.Fast.low(w)) == W.rank(w,base) : Nat}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      +s = Nat.mul(base,base)
      +t = Nat.mul(s,base)
      +r = W.rank(F.W4{a,b,c,d},base)
      +space : N.le(s,t) = (%N.mul_one(s) : N.le(_,t); N.mul_le_mul_left(1n,base,s,one))
      +za = Head.one(base,a,b,c,d,N.lt_of_lt_of_le(r,s,t,fit,space))
      +zb = Head.two(base,b,c,d,(%za : N.lt(W.rank(F.W4{_,b,c,d},base),s); fit))
      %Equal.sym(U32,a,0,za) : {Near.rank(base,F.W2{c,d}) == W.rank(F.W4{_,b,c,d},base) : Nat}
      %Equal.sym(U32,b,0,zb) : {Near.rank(base,F.W2{c,d}) == W.rank(F.W4{0,_,c,d},base) : Nat}
      Equal.sym(Nat,W.rank(F.W4{0,0,c,d},base),Near.rank(base,F.W2{c,d}),Whole.rank2(base,c,d))

def exact(+base: Nat,+half: Nat,+d: List<&2,U32>,+one: N.le(1n,base),pos: N.lt(0n,half),
    +word: {L.pow2(32n) == base : Nat},power: {L.pow2(U32.to_nat(16)) == half : Nat},square: {Nat.mul(half,half) == base : Nat},
    limbs: Big.limbs(d,half),+fit: N.lt(Big.value(half,d),Nat.mul(base,base))) ->
    {Near.rank(base,F.Fast.low(F.Big.w4(d))) == Big.value(half,d) : Nat}:
  +s = Nat.mul(base,base)
  +r = W.rank(F.Big.w4(d),base)
  +v = Big.value(half,d)
  +first : N.le(s,Nat.mul(s,base)) = (%N.mul_one(s) : N.le(_,Nat.mul(s,base)); N.mul_le_mul_left(1n,base,s,one))
  +second : N.le(Nat.mul(s,base),Pack.capacity(base)) = (%N.one_mul(Nat.mul(s,base)) : N.le(_,Pack.capacity(base)); N.mul_le_mul_right(1n,base,Nat.mul(s,base),one))
  +rank = Pack.exact(d,base,half,word,power,square,pos,limbs,N.lt_of_lt_of_le(v,s,Pack.capacity(base),fit,N.le_trans(s,Nat.mul(s,base),Pack.capacity(base),first,second)))
  Equal.trans(Nat,Near.rank(base,F.Fast.low(F.Big.w4(d))),r,v,
    low(base,F.Big.w4(d),one,(%Equal.sym(Nat,r,v,rank) : N.lt(_,s); fit)),rank)
