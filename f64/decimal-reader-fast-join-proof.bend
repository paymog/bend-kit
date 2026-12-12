import Base
import ./f64.bend as F
import ./decimal-reader-fast-width-proof.bend as Width
import ./decimal-reader-fast-interval-proof.bend as Interval
import ./decimal-reader-fast-accept-proof.bend as Accept
import ./decimal-quotient-word-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def endpoints(+s: U32,+e: U32,+w: F.W4,+goal: F.F64,+even: Bool,+c: Nat,+mm: Nat,+mp: Nat,+lo: Nat,+hi: Nat,
    point: Interval.Endpoint<even,c,mm,mp,lo,hi>,
    round_lo: Interval.Resident(even,c,mm,mp,lo) -> {F.under(s,e,w,False{}) == goal : F.F64},
    round_hi: Interval.Resident(even,c,mm,mp,hi) -> {F.under(s,e,F.W4.add(w,F.W4{0,0,0,2}),False{}) == goal : F.F64}) ->
    Accept.One<F.under(s,e,w,False{}),F.under(s,e,F.W4.add(w,F.W4{0,0,0,2}),False{}),goal>:
  match point:
    case Interval.Left{proof}: Accept.Low{round_lo(proof)}
    case Interval.Right{proof}: Accept.High{round_hi(proof)}

def exact(+s: U32,+e: U32,+w: F.W4,+flag: Bool,+goal: F.F64,+base: Nat,+even: Bool,
    +m: Nat,+factor: Nat,+c: Nat,+mm: Nat,+mp: Nat,+x: Nat,+unit: Nat,
    width: N.lt(1n+Nat.double(m),factor),pos: N.lt(0n,mp),balance: {c == Nat.mul(Nat.double(m),mp) : Nat},
    room: N.le(Nat.mul(2n,factor),W.rank(w,base)),
    +lower: N.le(Nat.mul(W.rank(w,base),unit),x),upper: N.le(x,Nat.mul(W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),unit)),
    step: {Nat.add(Nat.mul(W.rank(w,base),unit),Nat.mul(2n,unit)) == Nat.mul(W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),unit) : Nat},
    inside: Interval.Resident(even,c,mm,mp,x),nz: {F.F64.is_zero(goal) == False{} : Bool},
    round_lo: Interval.Resident(even,c,mm,mp,Nat.mul(W.rank(w,base),unit)) -> {F.under(s,e,w,False{}) == goal : F.F64},
    round_hi: Interval.Resident(even,c,mm,mp,Nat.mul(W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),unit)) ->
      {F.under(s,e,F.W4.add(w,F.W4{0,0,0,2}),False{}) == goal : F.F64}) -> Accept.Accepted<F.Fast.read.round(s,e,F.Cached{w,flag}),goal>:
  (left,+right) = inside
  +rank = W.rank(w,base)
  +lo = Nat.mul(rank,unit)
  +hi = Nat.mul(W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),unit)
  +short = Width.exact(even,m,factor,mm,mp,c,x,rank,unit,hi,width,pos,balance,right,room,lower,step)
  Accept.rounded(s,e,w,flag,goal,endpoints(s,e,w,goal,even,c,mm,mp,lo,hi,
    Interval.enclosed(even,c,mm,mp,lo,x,hi,lower,upper,short,(left,right)),round_lo,round_hi),nz)
