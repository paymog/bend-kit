import Base
import ./decimal-cache-chain.bend as C
import ./decimal-cache-motion-proof.bend as M
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-walk-proof.bend as Walk
import ./trunc-proof.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def AtEnd(+base: Nat,+d: Nat,+n: Nat,+index: Nat,-tails: U32 & U32) -> Type:
  M.Reached<base,d,n,index,C.get(index),Pair.fst(U32,U32,tails),Pair.snd(U32,U32,tails)>

def up(hop: Nat,+base: Nat,+word: Nat,+d: Nat,+n: Nat,+idx: Nat,+l: U32,+h: U32,+count: Nat,+r: B.Radix<base,word>,
    c: C.Chain<True{},idx,l,h,count>,state: M.Reached<base,d,n,idx,C.get(idx),l,h>,fit: N.le(hop,count)) ->
    AtEnd(base,d,n,Nat.add(hop,idx),C.ends(hop,True{},idx,l,h,count,c)):
  match hop c state:
    case 0n _ st: st
    case 1n+j C.End{eq} _:
      Empty.absurd(AtEnd(base,d,n,Nat.add(1n+j,idx),(l,h)),Walk.no_steps(j,count,eq,fit))
    case 1n+ +j C.Step{+lo,+hi,+k,+left,eq,proof,tail} M.Reached{range,valid}:
      %N.add_succ(j,idx) : AtEnd(base,d,n,_,C.ends(j,True{},1n+idx,lo,hi,left,tail))
      up(j,base,word,d,n,1n+idx,lo,hi,left,r,tail,M.up(base,word,d,n,idx,l,h,lo,hi,k,r,range,proof),Walk.tail_budget(j,count,left,eq,fit))

def down(hop: Nat,idx: Nat,+base: Nat,+word: Nat,+d: Nat,+n: Nat,+l: U32,+h: U32,+count: Nat,+r: B.Radix<base,word>,
    c: C.Chain<False{},idx,l,h,count>,state: M.Reached<base,d,n,idx,C.get(idx),l,h>,fit: N.le(hop,count),valid: N.le(hop,idx)) ->
    AtEnd(base,d,n,Nat.sub(idx,hop),C.ends(hop,False{},idx,l,h,count,c)):
  match hop idx c state:
    case 0n +idx _ st:
      %Equal.sym(Nat,Nat.sub(idx,0n),idx,N.sub_zero(idx)) : AtEnd(base,d,n,_,(l,h))
      st
    case 1n+j 0n c _:
      Empty.absurd(AtEnd(base,d,n,Nat.sub(0n,1n+j),C.ends(1n+j,False{},0n,l,h,count,c)),T.false_true(valid))
    case 1n+j 1n+ +idx C.End{eq} _:
      Empty.absurd(AtEnd(base,d,n,Nat.sub(idx,j),(l,h)),Walk.no_steps(j,count,eq,fit))
    case 1n+ +j 1n+ +idx C.Step{+lo,+hi,+k,+left,eq,proof,tail} M.Reached{range,tail_flag}:
      down(j,idx,base,word,d,n,lo,hi,left,r,tail,M.down(base,word,d,n,idx,l,h,lo,hi,k,r,range,proof),Walk.tail_budget(j,count,left,eq,fit),valid)
