import Base
import ./decimal-render-significant-proof.bend as Significant
import ./decimal-printer-offset-proof.bend as O
import ./decimal-render-balance-proof.bend as Dec
import ./decimal-reader-scanner-ratio-proof.bend as Sc
import bend-mathlib@0.8.0.0/nat.bend as N

type Digits<-v: Nat,-nd: U32> is Data:
  Band{prior: Nat,rank: {U32.to_nat(nd) == 1n+prior : Nat},limit: N.le(1n+prior,20n),lo: N.le(Nat.pow(10n,prior),v),hi: N.lt(v,Nat.pow(10n,1n+prior))}

def coef_positive(c: Nat,+p: Nat,pos: N.lt(0n,Nat.mul(c,p))) -> N.lt(0n,c):
  match c:
    case 0n: pos
    case 1n+k: {==}

def nonzero(+coef: Nat,+eb: U32,+bias: U32,p: N.lt(0n,Sc.numerator(coef,eb,bias))) -> N.lt(0n,coef):
  coef_positive(coef,Dec.power(O.plus(eb,bias)),p)

def by_width(k: Nat,+v: Nat,+nd: U32,pos: N.lt(0n,v),rank: {U32.to_nat(nd) == k : Nat},limit: N.le(k,20n),width: Significant.width(k,v)) -> Digits<v,nd>:
  match k:
    case 0n:
      Empty.absurd(Digits<v,nd>,N.lt_irrefl(0n)((%width : N.lt(0n,_); pos)))
    case 1n+ +k0:
      (lo,hi) = width
      Band{k0,rank,limit,lo,hi}

def exact(+v: Nat,+nd: U32,pos: N.lt(0n,v),proof: Significant.Counted<v,nd,20n>) -> Digits<v,nd>:
  Significant.Counted{+k,rank,limit,width} = proof
  by_width(k,v,nd,pos,rank,limit,width)
