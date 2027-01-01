import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-fast-digits-proof.bend as Digits
import ./decimal-fast-length-proof.bend as Length
import ./div-restoring-step-proof.bend as Step
import bend-mathlib@0.8.0.0/nat.bend as N

def sticky_at(nz: Bool,+base: Nat,+r: F.W2,+pos: N.lt(0n,base),eq: {F.W2.nz(r) == nz : Bool}) -> {nz == Nat.is_lt(0n,W.rank(base,r)) : Bool}:
  match nz:
    case True{}: Equal.sym(Bool,Nat.is_lt(0n,W.rank(base,r)),True{},Length.positive(base,r,pos,eq))
    case False{}:
      %Equal.sym(Nat,W.rank(base,r),0n,Digits.rank_zero(base,r,eq)) : {False{} == Nat.is_lt(0n,_) : Bool}
      {==}

def sticky(+base: Nat,+r: F.W2,pos: N.lt(0n,base)) -> {F.W2.nz(r) == Nat.is_lt(0n,W.rank(base,r)) : Bool}:
  sticky_at(F.W2.nz(r),base,r,pos,{==})

def Output(+base: Nat,+D: Nat,+x: Nat,res: F.W4 & Bool) -> Type:
  (+q,s) = res
  (&r: Nat -> {Nat.add(Nat.mul(Q.rank(q,base),D),r) == x : Nat} & N.lt(r,D) & {s == Nat.is_lt(0n,r) : Bool})

def complete(+base: Nat,+D: Nat,+x: Nat,st: F.Step,pos: N.lt(0n,base),valid: Step.State(base,D,x,st)) ->
    Output(base,D,x,F.div.finish(st)):
  match st:
    case F.Step{+r,q}:
      (e,h) = valid
      (W.rank(base,r),e,h,sticky(base,r,pos))

