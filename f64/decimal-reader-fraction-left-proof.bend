import Base
import ./decimal-reader-fraction-proof.bend as F
import ./decimal-reader-left-proof.bend as Left
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Safe<-k: Nat,-r: Nat> is Data:
  Short{fit: N.le(k,63n)}
  Exact{zero: {r == 0n : Nat}}

def top_at(low: Bool,+rank: Nat,+top: Nat,test: {Nat.is_lt(top,53n) == low : Bool},
    lo: N.le(L.pow2(53n),rank),hi: N.lt(rank,L.pow2(1n+top))) -> N.le(53n,top):
  match low:
    case False{}: N.le_of_not_lt(top,53n,test)
    case True{}:
      +lower = L.pow2(53n)
      +upper = L.pow2(1n+top)
      +fits = N.succ_le_of_lt(top,53n,test)
      +le = Left.power_le(Nat.is_lt(1n+top,53n),1n+top,53n,{==},fits)
      Empty.absurd(N.le(53n,top),N.lt_irrefl(rank)(N.lt_of_lt_of_le(rank,upper,rank,hi,N.le_trans(upper,lower,rank,le,lo))))

def short(+rank: Nat,+top: Nat,+k: Nat,lo: N.le(L.pow2(53n),rank),hi: N.lt(rank,L.pow2(1n+top)),total: N.le(Nat.add(top,k),116n)) -> N.le(k,63n):
  +min = Nat.add(53n,k)
  +sum = Nat.add(k,53n)
  +lo_top = top_at(Nat.is_lt(top,53n),rank,top,{==},lo,hi)
  +bound = N.le_trans(min,Nat.add(top,k),116n,N.add_le_add_right(53n,top,k,lo_top),total)
  %N.add_sub_cancel(k,53n) : N.le(_,63n)
  N.sub_le_sub_right(sum,116n,(%N.add_comm(53n,k) : N.le(_,116n); bound),53n)

def at_floor(+e: U32,+k: Nat,at: {U32.is_lt(4097,e) == False{} : Bool},high: N.le(4097n,U32.to_nat(e)),
    room: N.le(k,U32.to_nat(U32.sub(e,4097)))) -> N.le(k,63n):
  +u = U32.to_nat(e)
  +low : N.le(u,4097n) = N.le_of_not_lt(4097n,u,(%L.u32_is_lt_nat(4097,e) : {_ == False{} : Bool}; at))
  +eq = L.u32_to_nat_inj(e,4097,N.le_antisymm(u,4097n,low,high))
  +zero : {U32.to_nat(U32.sub(e,4097)) == 0n : Nat} = Equal.cong(U32,Nat,y => U32.to_nat(U32.sub(y,4097)),e,4097,eq)
  N.le_trans(k,0n,63n,(%zero : N.le(k,_); room),{==})

def exact(+e: U32,+rank: Nat,+top: Nat,+k: Nat,+r: Nat,ready: F.Ready<e,rank,r>,
    high: N.le(4097n,U32.to_nat(e)),room: N.le(k,U32.to_nat(U32.sub(e,4097))),
    hi: N.lt(rank,L.pow2(1n+top)),total: N.le(Nat.add(top,k),116n)) -> Safe<k,r>:
  match ready:
    case F.MinExp{at}: Short{at_floor(e,k,at,high,room)}
    case F.Integral{zero}: Exact{zero}
    case F.Wide{width}: Short{short(rank,top,k,width,hi,total)}
