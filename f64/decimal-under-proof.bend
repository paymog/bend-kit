import Base
import ./f64.bend as F
import ./decimal-right-shift-proof.bend as Shift
import ./decimal-quotient-word-proof.bend as W
import ./decimal-restoring-proof.bend as Restore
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

def shifted(+base: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,low: {U32.is_lt(e,4097) == True{} : Bool},
    word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base)) -> Shifted<base,s,e,w,sticky>:
  +k = U32.sub(4097,e)
  from_pair(base,s,e,w,sticky,F.W4.shr(w,k),replay(s,e,w,sticky,low),Shift.exact(base,k,w,word,pos))
