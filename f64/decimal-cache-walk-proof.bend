import Base
import ./decimal-cache-chain.bend as C
import ./decimal-cache-motion-proof.bend as M
import ./decimal-cache-edge-proof.bend as B
import ./trunc-proof.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

type At<-base: Nat,-d: Nat,-n: Nat,-i: Nat> is Type:
  At{lo: U32,hi: U32,cert: M.Reached<base,d,n,i,C.get(i),lo,hi>}

def tail_budget(+k: Nat,+n: Nat,+left: Nat,eq: {n == 1n+left : Nat},fit: N.le(1n+k,n)) -> N.le(k,left):
  h : N.le(1n+k,1n+left) = (%eq : N.le(1n+k,_); fit)
  h

def no_steps(+k: Nat,+n: Nat,eq: {n == 0n : Nat},fit: N.le(1n+k,n)) -> Empty:
  T.false_true((%eq : N.le(1n+k,_); fit))

def up(k: Nat,+base: Nat,+word: Nat,+d: Nat,+n: Nat,+i: Nat,+lo: U32,+hi: U32,+count: Nat,
    +r: B.Radix<base,word>,c: C.Chain<True{},i,lo,hi,count>,s: M.Reached<base,d,n,i,C.get(i),lo,hi>,fit: N.le(k,count)) ->
    At<base,d,n,Nat.add(k,i)>:
  match k c s:
    case 0n _ state:
      At{lo,hi,state}
    case 1n+j C.End{eq} _:
      Empty.absurd(At<base,d,n,Nat.add(1n+j,i)>,no_steps(j,count,eq,fit))
    case 1n+ +j C.Step{+l,+h,+step,+left,eq,proof,tail} M.Reached{old,valid}:
      %N.add_succ(j,i) : At<base,d,n,_>
      up(j,base,word,d,n,1n+i,l,h,left,r,tail,M.up(base,word,d,n,i,lo,hi,l,h,step,r,old,proof),tail_budget(j,count,left,eq,fit))

def down(k: Nat,i: Nat,+base: Nat,+word: Nat,+d: Nat,+n: Nat,+lo: U32,+hi: U32,+count: Nat,
    +r: B.Radix<base,word>,c: C.Chain<False{},i,lo,hi,count>,s: M.Reached<base,d,n,i,C.get(i),lo,hi>,fit: N.le(k,count),valid: N.le(k,i)) ->
    At<base,d,n,Nat.sub(i,k)>:
  match k i c s:
    case 0n +i _ state:
      %Equal.sym(Nat,Nat.sub(i,0n),i,N.sub_zero(i)) : At<base,d,n,_>
      At{lo,hi,state}
    case 1n+j 0n _ _:
      Empty.absurd(At<base,d,n,Nat.sub(0n,1n+j)>,T.false_true(valid))
    case 1n+j 1n+ +i C.End{eq} _:
      Empty.absurd(At<base,d,n,Nat.sub(i,j)>,no_steps(j,count,eq,fit))
    case 1n+ +j 1n+ +i C.Step{+l,+h,+step,+left,eq,proof,tail} M.Reached{old,cell}:
      down(j,i,base,word,d,n,l,h,left,r,tail,M.down(base,word,d,n,i,lo,hi,l,h,step,r,old,proof),tail_budget(j,count,left,eq,fit),valid)
