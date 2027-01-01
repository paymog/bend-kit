import Base
import ./f64.bend as F
import ./decimal-positive-cut-proof.bend as Cut
import ./decimal-reader-positive-scale-proof.bend as Scale
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-limb-proof.bend as Big
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-align-proof.bend as Align
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exponent_at(+e: U32,+drop: U32,+block: U32,+bias: U32) -> U32:
  U32.add(U32.add(e,U32.mul(drop,block)),bias)

def exponent(+e: U32,+drop: U32) -> U32:
  exponent_at(e,drop,16,5235)

def rank_exp(+e: U32,+drop: U32,+block: U32,+bias: U32,+base: Nat,+word: {L.pow2(32n) == base : Nat},
    +room: N.lt(Nat.add(Nat.add(U32.to_nat(e),Nat.mul(U32.to_nat(drop),U32.to_nat(block))),U32.to_nat(bias)),base)) ->
    {Nat.add(Nat.add(U32.to_nat(e),Nat.mul(U32.to_nat(drop),U32.to_nat(block))),U32.to_nat(bias)) == U32.to_nat(exponent_at(e,drop,block,bias)) : Nat}:
  +n = U32.to_nat(e)
  +k = Nat.mul(U32.to_nat(drop),U32.to_nat(block))
  +v = Nat.add(n,k)
  +b = U32.to_nat(bias)
  +sum = Nat.add(v,b)
  +part = U32.mul(drop,block)
  +lo = U32.add(e,part)
  +vl : N.lt(v,base) = N.lt_of_le_of_lt(v,sum,base,N.le_add_right(v,b),room)
  +kl = N.lt_of_le_of_lt(k,v,base,N.le_add_left(k,n),vl)
  +p = L.u32_mul_nat(drop,block,(%Equal.sym(Nat,L.pow2(32n),base,word) : N.lt(k,_); kl))
  +r = Align.add_width(e,part,n,k,base,word,{==},p,vl)
  Equal.sym(Nat,U32.to_nat(exponent_at(e,drop,block,bias)),sum,Align.add_width(lo,bias,v,b,base,word,r,{==},room))

def cut(+base: Nat,+radix: Nat,+sign: U32,+e: U32,+drop: U32,+xs: List<&2,U32>,+digits: Nat,+source: F.F64,+goal: F.F64,
    radix_eq: {L.pow2(16n) == radix : Nat},
    value: {Big.value(radix,xs) == Nat.mul(digits,Nat.pow(5n,U32.to_nat(e))) : Nat},
    exp: {Nat.add(Nat.add(U32.to_nat(e),Nat.mul(U32.to_nat(drop),16n)),5235n) == U32.to_nat(exponent(e,drop)) : Nat},
    ready: Raw.Ready<exponent(e,drop),W.rank(F.Big.w4(Cut.back(xs,U32.to_nat(drop))),base),Big.value(radix,Cut.front(xs,U32.to_nat(drop)))>,
    retained: Cut.Cut<base,radix,sign,e,drop,xs,source>,
    round: Raw.Replay(base,sign,Nat.mul(digits,Nat.pow(10n,U32.to_nat(e))),1n,5235n,goal)) -> {source == goal : F.F64}:
  Cut.Cut{balance,fit,loss,step} = retained
  +k = U32.to_nat(drop)
  +n = U32.to_nat(e)
  +x = exponent(e,drop)
  +w = F.Big.w4(Cut.back(xs,k))
  +sticky = F.Big.any(Cut.front(xs,k))
  +r = Big.value(radix,Cut.front(xs,k))
  +v = Big.value(radix,xs)
  +d = Nat.pow(radix,k)
  +C = Nat.mul(digits,Nat.pow(10n,n))
  +a = Nat.mul(v,L.pow2(U32.to_nat(x)))
  +b = Nat.mul(C,Nat.mul(d,L.pow2(5235n)))
  +cross = Equal.trans(Nat,Nat.mul(a,1n),a,b,N.mul_one(a),Scale.cross(digits,v,radix,k,n,5235n,U32.to_nat(x),radix_eq,value,exp))
  Equal.trans(F.F64,source,F.under(sign,x,w,sticky),goal,step,round(x,w,sticky,Raw.Exact{v,d,r,balance,fit,loss,cross,ready}))
