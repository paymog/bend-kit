import Base
import ./decimal-order-proof.bend as Canon
import ./decimal-positive-cut-proof.bend as Cut
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-cutoff-scale-proof.bend as Power
import ./trunc-proof.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def cons(t: List<&2,U32>,+base: Nat,+x: U32,can: Canon.canonical(Con{x,t},base)) -> N.le(Nat.pow(base,Cut.count(t)),Big.value(base,Con{x,t})):
  match t:
    case Nil{}:
      (digit,pos,rest) = can
      N.succ_le_of_lt(0n,Big.value(base,Con{x,Nil{}}),pos)
    case Con{+y,+ys}:
      (digit,pos,rest) = can
      +tail : List<&2,U32> = Con{y,ys}
      +p = Nat.pow(base,Cut.count(ys))
      +v = Big.value(base,tail)
      +m = Nat.mul(v,base)
      +z = Big.value(base,Con{x,tail})
      +lo = Nat.mul(p,base)
      %N.mul_comm(p,base) : N.le(_,z)
      N.le_trans(lo,m,z,N.mul_le_mul_right(p,v,base,cons(ys,base,y,rest)),N.le_add_right(m,U32.to_nat(x)))

def below(xs: List<&2,U32>,+base: Nat,+limit: Nat,bp: N.lt(0n,base),can: Canon.canonical(xs,base),
    rank: N.lt(Big.value(base,xs),Nat.pow(base,limit))) -> N.le(Cut.count(xs),limit):
  match xs:
    case Nil{}: N.zero_le(limit)
    case Con{+x,+t}:
      +p = Nat.pow(base,Cut.count(t))
      +v = Big.value(base,Con{x,t})
      +max = Nat.pow(base,limit)
      N.succ_le_of_lt(Cut.count(t),limit,Power.index_lt(Cut.count(t),limit,base,bp,N.lt_of_le_of_lt(p,v,max,cons(t,base,x,can),rank)))

def drop(k: Nat,xs: List<&2,U32>,+base: Nat,can: Canon.canonical(xs,base)) -> Canon.canonical(Cut.back(xs,k),base):
  match k xs:
    case 0n Nil{}: can
    case 0n Con{x,t}: can
    case 1n+j Nil{}: Unit{}
    case 1n+ +j Con{x,+t}:
      (digit,pos,rest) = can
      drop(j,t,base,rest)

def positive(xs: List<&2,U32>,+base: Nat,can: Canon.canonical(xs,base),width: N.lt(0n,Cut.count(xs))) -> N.lt(0n,Big.value(base,xs)):
  match xs:
    case Nil{}:
      Empty.absurd(N.lt(0n,Big.value(base,Nil{})),T.false_true(width))
    case Con{x,t}:
      (digit,pos,rest) = can
      pos
