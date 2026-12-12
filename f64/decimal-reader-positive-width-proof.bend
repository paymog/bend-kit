import Base
import ./f64.bend as F
import ./decimal-positive-cut-proof.bend as Cut
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-reader-limb-bound-proof.bend as Limb
import ./decimal-quotient-word-proof.bend as W
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ../bits/field-proof.bend as Field
import ./trunc-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def at_least(xs: List<&2,U32>,+radix: Nat,+k: Nat,can: Canon.canonical(xs,radix),len: {Cut.count(xs) == 1n+k : Nat}) ->
    N.le(Nat.pow(radix,k),Big.value(radix,xs)):
  match xs:
    case Nil{}: Empty.absurd(N.le(Nat.pow(radix,k),Big.value(radix,Nil{})),T.false_true(Equal.cong(Nat,Bool,j => Nat.is_lt(0n,j),0n,1n+k,len)))
    case Con{+x,+t}:
      +n = Cut.count(t)
      +eq = N.add_left_cancel(1n,n,k,len)
      %Equal.cong(Nat,Nat,j => Nat.pow(radix,j),n,k,eq) : N.le(_,Big.value(radix,Con{x,t}))
      Limb.cons(t,radix,x,can)

def Wide_at(+base: Nat,+radix: Nat,+xs: List<&2,U32>,+u: U32,+drop: U32,+bits: Nat,
    power: {Nat.pow(radix,7n) == L.pow2(bits) : Nat},enough: N.lt(53n,bits),
    exact: {W.rank(F.Big.w4(Cut.back(xs,U32.to_nat(drop))),base) == Big.value(radix,Cut.back(xs,U32.to_nat(drop))) : Nat},
    lower: N.le(Nat.pow(radix,7n),Big.value(radix,Cut.back(xs,U32.to_nat(drop))))) ->
    Raw.Ready<u,W.rank(F.Big.w4(Cut.back(xs,U32.to_nat(drop))),base),Big.value(radix,Cut.front(xs,U32.to_nat(drop)))>:
  +kept = Cut.back(xs,U32.to_nat(drop))
  +rank = W.rank(F.Big.w4(kept),base)
  +v = Big.value(radix,kept)
  +p = L.pow2(53n)
  +q = L.pow2(bits)
  Raw.Wide{N.le_trans(p,q,rank,N.le_of_lt(p,q,Field.pow2_lt(53n,bits,enough)),
    (%Equal.sym(Nat,rank,v,exact) : N.le(q,_); %power : N.le(_,v); lower))}

def packed(+base: Nat,+radix: Nat,+xs: List<&2,U32>,+u: U32,+drop: U32,+bits: Nat,
    power: {Nat.pow(radix,7n) == L.pow2(bits) : Nat},enough: N.lt(53n,bits),
    word: {L.pow2(32n) == base : Nat},radix_word: {L.pow2(U32.to_nat(16)) == radix : Nat},
    +square: {Nat.mul(radix,radix) == base : Nat},pos: N.lt(0n,radix),
    can: Canon.canonical(xs,radix),size: {Nat.add(8n,U32.to_nat(drop)) == Cut.count(xs) : Nat},decomp: Cut.Split<radix,xs,U32.to_nat(drop)>) ->
    Raw.Ready<u,W.rank(F.Big.w4(Cut.back(xs,U32.to_nat(drop))),base),Big.value(radix,Cut.front(xs,U32.to_nat(drop)))>:
  Cut.Split{limbs,length,value,residue} = decomp
  +k = U32.to_nat(drop)
  +kept = Cut.back(xs,k)
  +rank = W.rank(F.Big.w4(kept),base)
  +v = Big.value(radix,kept)
  +len = Cut.cancel_length(Cut.count(kept),8n,k,Cut.count(xs),length,size)
  +eq = Cut.kept_rank(base,radix,kept,word,radix_word,square,pos,(%Equal.sym(Nat,Cut.count(kept),8n,len) : N.le(_,8n); {==}),Cut.duplicate(kept,radix,limbs))
  Wide_at(base,radix,xs,u,drop,bits,power,enough,eq,at_least(kept,radix,7n,Limb.drop(k,xs,radix,can),len))

def front_zero(+radix: Nat,xs: List<&2,U32>) -> {Big.value(radix,Cut.front(xs,0n)) == 0n : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}: {==}

def zero(+base: Nat,+radix: Nat,+xs: List<&2,U32>,+u: U32,+drop: U32,z: {U32.to_nat(drop) == 0n : Nat}) ->
    Raw.Ready<u,W.rank(F.Big.w4(Cut.back(xs,U32.to_nat(drop))),base),Big.value(radix,Cut.front(xs,U32.to_nat(drop)))>:
  Raw.Integral{Equal.trans(Nat,Big.value(radix,Cut.front(xs,U32.to_nat(drop))),Big.value(radix,Cut.front(xs,0n)),0n,
    Equal.cong(Nat,Nat,k => Big.value(radix,Cut.front(xs,k)),U32.to_nat(drop),0n,z),front_zero(radix,xs))}
