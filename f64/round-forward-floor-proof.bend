import Base
import ./f64.bend as F
import ./decimal-reader-left-route-proof.bend as Left
import ./decimal-reader-left-floor-proof.bend as Floor
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-reader-target-proof.bend as Target
import ./decimal-reader-normalize-right-proof.bend as Normal
import ./decimal-norm-route-proof.bend as Route
import ./decimal-reader-left-proof.bend as Shift
import ./decimal-reader-right-proof.bend as Right
import ./decimal-reader-word-band-proof.bend as Band
import ./decimal-reader-right-route-proof.bend as Word
import ./decimal-quotient-word-proof.bend as W
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-cache-product-interval-proof.bend as Cast
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def floor_left(+s: U32,+top: U32,+w: F.W4,+sticky: Bool,nz: {F.W4.nz(w) == True{} : Bool},
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},+small: N.lt(U32.to_nat(top),116n)) ->
    {F.norm.go(F.Norm{s,4097,w,sticky}) == F.round.go(s,4097,w,sticky) : F.F64}:
  +t = U32.to_nat(top)
  +k = Left.amount(top)
  +out = F.round.go(s,4097,w,sticky)
  %Equal.sym(Bool,F.W4.nz(w),True{},nz) : {F.norm.z(_,s,4097,w,sticky) == out : F.F64}
  %Equal.sym(Maybe<&2,U32>,F.W4.msb(w),Some{top},head) : {F.norm.top(_,s,4097,w,sticky) == out : F.F64}
  %Equal.sym(Bool,U32.is_gt(top,116),False{},Guard.not_gt(top,116,N.le_of_lt(t,116n,small))) : {F.norm.hi(_,top,s,4097,w,sticky) == out : F.F64}
  %Equal.sym(Bool,U32.is_lt(top,116),True{},Target.low_flag(top,116,small)) : {F.norm.lo(_,top,s,4097,w,sticky) == out : F.F64}
  Floor.on_move(s,4097,k,w,sticky,{==},N.zero_le(U32.to_nat(k)),Route.move(s,4097,top,w,sticky))

def floor_nonzero(small: Bool,+s: U32,+top: U32,+w: F.W4,+sticky: Bool,nz: {F.W4.nz(w) == True{} : Bool},
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},le: N.le(U32.to_nat(top),116n),
    test: {Nat.is_lt(U32.to_nat(top),116n) == small : Bool}) ->
    {F.norm.go(F.Norm{s,4097,w,sticky}) == F.round.go(s,4097,w,sticky) : F.F64}:
  match small:
    case True{}: floor_left(s,top,w,sticky,nz,head,test)
    case False{}:
      +rank = N.le_antisymm(U32.to_nat(top),116n,le,N.le_of_not_lt(U32.to_nat(top),116n,test))
      +eq = L.u32_to_nat_inj(top,116,rank)
      Normal.straight(s,4097,w,sticky,nz,Equal.trans(Maybe<&2,U32>,F.W4.msb(w),Some{top},Some{116},head,
        Equal.cong(U32,Maybe<&2,U32>,k => Some{k},top,116,eq)))

def no_top(nz: Bool,+s: U32,+w: F.W4,+sticky: Bool,head: {F.W4.msb(w) == None{} : Maybe<&2,U32>}) ->
    {F.norm.z(nz,s,4097,w,sticky) == F.F64.zero.sign(s) : F.F64}:
  match nz:
    case False{}: {==}
    case True{}:
      %Equal.sym(Maybe<&2,U32>,F.W4.msb(w),None{},head) : {F.norm.top(_,s,4097,w,sticky) == F.F64.zero.sign(s) : F.F64}
      {==}

def top_limit(small: Bool,+x: Nat,+t: Nat,test: {Nat.is_lt(t,117n) == small : Bool},lo: N.le(L.pow2(t),x),hi: N.lt(x,L.pow2(117n))) -> N.le(t,116n):
  match small:
    case True{}: N.le_of_lt_succ(t,116n,test)
    case False{}:
      +le = N.le_of_not_lt(t,117n,test)
      +z = L.pow2(t)
      +b = L.pow2(117n)
      +lower = N.le_trans(b,z,x,Shift.power_le(Nat.is_lt(117n,t),117n,t,{==},le),lo)
      Empty.absurd(N.le(t,116n),N.lt_irrefl(x)(N.lt_of_lt_of_le(x,b,x,hi,lower)))

def adjust_bound(+q: Nat,+n: Nat,+r: Nat,+k: Nat,+cut: Nat,+cap: Nat,
    +step: {Nat.add(Nat.mul(q,L.pow2(k)),r) == n : Nat},limit: {L.pow2(cut) == cap : Nat},
    width: N.le(1n,k),fit: N.lt(n,L.pow2(1n+cut))) -> N.lt(q,cap):
  +b = L.pow2(cut)
  +d = L.pow2(k)
  +large = Nat.mul(cap,d)
  +little = Nat.mul(b,L.pow2(1n))
  +eq = Equal.trans(Nat,little,L.pow2(Nat.add(cut,1n)),L.pow2(1n+cut),Pow.split_power(cut,1n,Nat.add(cut,1n),{==}),
    Equal.cong(Nat,Nat,L.pow2,Nat.add(cut,1n),1n+cut,N.add_comm(cut,1n)))
  +grown = N.mul_le_mul_left(L.pow2(1n),d,b,Shift.power_le(Nat.is_lt(1n,k),1n,k,{==},width))
  +le = Cast.le_right_at(little,Nat.mul(b,d),large,Equal.cong(Nat,Nat,t => Nat.mul(t,d),b,cap,limit),grown)
  Right.floor_bound(q,n,r,cap,d,step,N.lt_of_lt_of_le(n,little,large,(%Equal.sym(Nat,little,L.pow2(1n+cut),eq) : N.lt(n,_); fit),le))
