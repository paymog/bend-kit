import Base
import ./f64.bend as F
import ./decimal-reader-cell-proof.bend as C
import ./decimal-reader-subnormal-proof.bend as Replay
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-residue-proof.bend as Residue
import ./decimal-retained-proof.bend as Round
import ./decimal-nearest-proof.bend as Near
import ./decimal-quotient-word-proof.bend as W
import ./decimal-right-shift-proof.bend as Shift
import ./decimal-restoring-proof.bend as Restore
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def floor_bound_case(flag: Bool,+q: Nat,+n: Nat,+lost: Nat,+cap: Nat,+f: Nat,
    test: {Nat.is_lt(q,cap) == flag : Bool},eq: {Nat.add(Nat.mul(q,f),lost) == n : Nat},fit: N.lt(n,Nat.mul(cap,f))) -> N.lt(q,cap):
  match flag:
    case True{}: test
    case False{}:
      +a = Nat.mul(q,f)
      +b = Nat.mul(cap,f)
      +ge = N.le_of_not_lt(q,cap,test)
      Empty.absurd(N.lt(q,cap),N.lt_irrefl(n)(N.lt_of_lt_of_le(n,b,n,fit,
        N.le_trans(b,a,n,N.mul_le_mul_right(cap,q,f,ge),(%eq : N.le(a,_); N.le_add_right(a,lost))))))

def floor_bound(+q: Nat,+n: Nat,+lost: Nat,+cap: Nat,+f: Nat,
    eq: {Nat.add(Nat.mul(q,f),lost) == n : Nat},fit: N.lt(n,Nat.mul(cap,f))) -> N.lt(q,cap):
  floor_bound_case(Nat.is_lt(q,cap),q,n,lost,cap,f,{==},eq,fit)

type Expected<-base: Nat,-lim: Nat,-s: U32,-e: U32,-scale: Nat,-n: Nat,-d: Nat,-r: Nat,-goal: F.F64> is Type:
  Expected{target: F.W2,
    cell: C.Cell(Bool.not(C.odd(Inc.decode(base,target))),Inc.decode(base,target),Nat.double(Nat.add(Nat.mul(n,d),r)),
      Nat.mul(Nat.mul(base,base),Nat.mul(scale,d))),
    emit: {Near.carry_of(s,e,target,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) == goal : F.F64}}

def from_shift(+base: Nat,+half: Nat,+lim: Nat,+source: F.F64,+s: U32,+e: U32,+f: Nat,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,half_pos: N.lt(0n,half),+f_pos: N.lt(0n,f),+den_pos: N.lt(0n,d),fit: N.lt(r,d),
    loss: {sticky == Nat.is_lt(0n,r) : Bool},within: N.lt(W.rank(w,base),Nat.mul(Nat.mul(lim,Nat.mul(Nat.mul(base,base),base)),f)),
    out: F.W4 & Bool,step: {source == F.norm.right.pair(s,e,sticky,out) : F.F64},shift: Restore.Restored(base,W.rank(w,base),f,out),
    expected: Expected<base,lim,s,e,f,W.rank(w,base),d,r,goal>) -> {source == goal : F.F64}:
  Normal.Constants{+word,twice,half_word,span,cut,limit,room} = constants
  (+q,+lost) = out
  (+j,+balance,low_fit,low_loss) = shift
  Expected{+target,cell,emit} = expected
  +m = Inc.decode(base,target)
  +lost_sticky = Bool.or(sticky,lost)
  +cap = Nat.mul(lim,Nat.mul(Nat.mul(base,base),base))
  +rank = W.rank(w,base)
  Equal.trans(F.F64,source,Near.carry_of(s,e,target,Nat.is_lt(m,Nat.mul(lim,base))),goal,
    Replay.replay_shift(base,half,lim,source,s,e,f,w,sticky,d,r,target,q,lost,word,twice,half_word,half_pos,f_pos,den_pos,cell,step,
      Round.round_from_rank(s,e,lost_sticky,base,lim,q,word,cut,limit,floor_bound(W.rank(q,base),rank,j,cap,f,balance,within),room),
      Residue.shifted(W.rank(q,base),rank,f,d,r,j,sticky,lost,balance,low_fit,fit,den_pos,low_loss,loss)),emit)

def exact(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+sh: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,+word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),den_pos: N.lt(0n,d),
    fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    within: N.lt(W.rank(w,base),Nat.mul(Nat.mul(lim,Nat.mul(Nat.mul(base,base),base)),L.pow2(U32.to_nat(sh)))),
    expected: Expected<base,lim,s,U32.add(e,sh),L.pow2(U32.to_nat(sh)),W.rank(w,base),d,r,goal>) ->
    {F.norm.right.sh(sh,s,e,w,sticky) == goal : F.F64}:
  from_shift(base,half,lim,F.norm.right.sh(sh,s,e,w,sticky),s,U32.add(e,sh),L.pow2(U32.to_nat(sh)),w,sticky,d,r,goal,
    constants,half_pos,Field.pow2_pos(U32.to_nat(sh)),den_pos,fit,loss,within,F.W4.shr(w,sh),{==},
    Shift.exact(base,sh,w,word,(%word : N.lt(0n,_); Field.pow2_pos(32n))),expected)
