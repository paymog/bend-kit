import Base
import ./f64.bend as F
import ./decimal-large-shift-proof.bend as Large
import ./decimal-quotient-word-proof.bend as W
import ./decimal-nearest-proof.bend as Near
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as Field
import ../lemmas/lemmas.bend as Local
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def High(+limit: Nat,w: F.W4) -> Type:
  match w:
    case F.W4{a,b,c,d}: N.lt(U32.to_nat(a),limit)

def from_rank(+base: Nat,+limit: Nat,w: F.W4,
    bound: N.lt(W.rank(w,base),Nat.mul(limit,Nat.mul(Nat.mul(base,base),base)))) -> High(limit,w):
  match w:
    case F.W4{+a,+b,+c,+d}:
      +p = Nat.mul(Nat.mul(base,base),base)
      +tail = W.push(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d))
      +h = Nat.mul(U32.to_nat(a),p)
      +w : F.W4 = F.W4{a,b,c,d}
      +low : N.le(h,W.rank(w,base)) =
        (%Equal.sym(Nat,W.rank(w,base),Nat.add(h,tail),Large.group_three(base,U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(d))) :
          N.le(h,_); N.le_add_right(h,tail))
      N.lt_of_mul_lt_mul_right(U32.to_nat(a),limit,p,N.lt_of_le_of_lt(h,W.rank(w,base),Nat.mul(limit,p),low,bound))

def mask_at(+a: U32,+width: U32,+limit: Nat,+bits: U32,power: {L.pow2(U32.to_nat(width)) == limit : Nat},
    cut: {Bits.mask(width) == bits : U32},fit: N.le(U32.to_nat(width),32n),high: N.lt(U32.to_nat(a),limit)) ->
    {U32.and(a,bits) == a : U32}:
  %cut : {U32.and(a,_) == a : U32}
  Field.and_mask_small(a,width,fit,(%Equal.sym(Nat,L.pow2(U32.to_nat(width)),limit,power) : N.lt(U32.to_nat(a),_); high))

def mask(+a: U32,+limit: Nat,power: {L.pow2(U32.to_nat(21)) == limit : Nat},high: N.lt(U32.to_nat(a),limit)) ->
    {U32.and(a,2097151) == a : U32}:
  mask_at(a,21,limit,2097151,power,{==},{==},high)

def same_power(n: Nat) -> {Local.pow2(n) == L.pow2(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p: Equal.cong(Nat,Nat,Nat.double,Local.pow2(p),L.pow2(p),same_power(p))

def local_width(+n: Nat,+base: Nat,word: {L.pow2(n) == base : Nat}) -> {Local.pow2(n) == base : Nat}:
  Equal.trans(Nat,Local.pow2(n),L.pow2(n),base,same_power(n),word)

def nearest_at(+sign: U32,+exp: U32,+sticky: Bool,+base: Nat,+limit: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat},power: {L.pow2(U32.to_nat(21)) == limit : Nat},
    +top: N.lt(U32.to_nat(a),limit),room: N.lt(limit,base)) -> Near.Replay<sign,exp,a,b,c,d,sticky,base,limit>:
  Near.aligned_round(sign,exp,a,b,c,d,sticky,base,limit,local_width(32n,base,word),cut,mask(a,limit,power,top),top,room)

def Rounded(+sign: U32,+exp: U32,+sticky: Bool,+base: Nat,+limit: Nat,w: F.W4) -> Type:
  match w:
    case F.W4{a,b,c,d}: Near.Replay<sign,exp,a,b,c,d,sticky,base,limit>

def nearest(+sign: U32,+exp: U32,+sticky: Bool,+base: Nat,+limit: Nat,w: F.W4,
    word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat},power: {L.pow2(U32.to_nat(21)) == limit : Nat},
    top: High(limit,w),room: N.lt(limit,base)) -> Rounded(sign,exp,sticky,base,limit,w):
  match w:
    case F.W4{a,b,c,d}: nearest_at(sign,exp,sticky,base,limit,a,b,c,d,word,cut,power,top,room)

def round_from_rank(+sign: U32,+exp: U32,+sticky: Bool,+base: Nat,+limit: Nat,+w: F.W4,
    word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat},power: {L.pow2(U32.to_nat(21)) == limit : Nat},
    bound: N.lt(W.rank(w,base),Nat.mul(limit,Nat.mul(Nat.mul(base,base),base))),room: N.lt(limit,base)) ->
    Rounded(sign,exp,sticky,base,limit,w):
  nearest(sign,exp,sticky,base,limit,w,word,cut,power,from_rank(base,limit,w,bound),room)
