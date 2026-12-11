import Base
import ./f64.bend as F
import ./decimal-small-shift-proof.bend as Small
import ./decimal-quotient-word-proof.bend as W
import ./decimal-restoring-proof.bend as Restore
import ./round-normal-proof.bend as Normal
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def replay(+s: U32,+e: U32,+w: F.W4,+sticky: Bool,low: {U32.is_lt(e,4097) == True{} : Bool}) ->
    {F.under(s,e,w,sticky) == F.under.pair(s,sticky,F.W4.shr(w,U32.sub(4097,e))) : F.F64}:
  %Equal.sym(Bool,U32.is_lt(e,4097),True{},low) :
    {F.under.low(_,e,s,w,sticky) == F.under.pair(s,sticky,F.W4.shr(w,U32.sub(4097,e))) : F.F64}
  {==}

def unshifted(+s: U32,+e: U32,+w: F.W4,+sticky: Bool,high: {U32.is_lt(e,4097) == False{} : Bool}) ->
    {F.under(s,e,w,sticky) == F.norm.go(F.Norm{s,e,w,sticky}) : F.F64}:
  %Equal.sym(Bool,U32.is_lt(e,4097),False{},high) :
    {F.under.low(_,e,s,w,sticky) == F.norm.go(F.Norm{s,e,w,sticky}) : F.F64}
  {==}

type Shifted<-base: Nat,-s: U32,-e: U32,-w: F.W4,-sticky: Bool> is Type:
  Shifted{word: F.W4,lost: Bool,rem: Nat,
    rank: {Nat.add(Nat.mul(W.rank(word,base),L.pow2(U32.to_nat(U32.sub(4097,e)))),rem) == W.rank(w,base) : Nat},
    bound: N.lt(rem,L.pow2(U32.to_nat(U32.sub(4097,e)))),
    loss: {lost == Nat.is_lt(0n,rem) : Bool},
    step: {F.under(s,e,w,sticky) == F.norm.go(F.Norm{s,4097,word,Bool.or(sticky,lost)}) : F.F64}}

def from_pair(+base: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,out: F.W4 & Bool,
    step: {F.under(s,e,w,sticky) == F.under.pair(s,sticky,out) : F.F64},
    restored: Restore.Restored(base,W.rank(w,base),L.pow2(U32.to_nat(U32.sub(4097,e))),out)) -> Shifted<base,s,e,w,sticky>:
  (+q,+lost) = out
  (r,(rank,bound,loss)) = restored
  Shifted{q,lost,r,rank,bound,loss,step}

def positive_shift(+e: U32,low: {U32.is_lt(e,4097) == True{} : Bool}) ->
    {U32.is_zero(U32.sub(4097,e)) == False{} : Bool}:
  +n = U32.to_nat(e)
  +k = U32.sub(4097,e)
  +h : N.lt(n,4097n) = (%L.u32_is_lt_nat(e,4097) : {_ == True{} : Bool}; low)
  Normal.nonzero(k,(%Equal.sym(Nat,U32.to_nat(k),Nat.sub(4097n,n),L.u32_sub_nat(4097,e,N.le_of_lt(n,4097n,h))) :
    N.lt(0n,_); N.sub_pos_of_lt(n,4097n,h)))

def small(+base: Nat,+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,+d: U32,+sticky: Bool,
    +low: {U32.is_lt(e,4097) == True{} : Bool},fit: N.lt(U32.to_nat(U32.sub(4097,e)),32n),
    word: {L.pow2(32n) == base : Nat}) -> Shifted<base,s,e,F.W4{a,b,c,d},sticky>:
  +k = U32.sub(4097,e)
  +w : F.W4 = F.W4{a,b,c,d}
  from_pair(base,s,e,w,sticky,F.W4.shr(w,k),replay(s,e,w,sticky,low),Small.nonzero_right(k,base,a,b,c,d,fit,positive_shift(e,low),word))
