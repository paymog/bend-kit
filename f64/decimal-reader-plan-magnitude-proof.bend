import Base
import ./f64.bend as F
import ./decimal-reader-plan-proof.bend as Plan
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-grid-transport-proof.bend as Transport
import ./decimal-reader-native-binade-proof.bend as Point
import ./decimal-reader-magnitude-proof.bend as Bounds
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rank(+base: Nat,+lim: Nat,+s: U32,+C: Nat,+D: Nat,+goal: F.F64,plan: Plan.GridPlan<base,lim,s,C,D,goal>) -> Nat:
  Plan.GridPlan{w,a,q,be,center,cell,position,finite,emit} = plan
  Inc.decode(base,w)

type Prepared<-base: Nat,-lim: Nat,-s: U32,-C: Nat,-D: Nat,-goal: F.F64> is Type:
  Certified{plan: Plan.GridPlan<base,lim,s,C,D,goal>,pos: N.lt(0n,C),lower: N.le(D,Nat.mul(C,L.pow2(1075n))),upper: N.lt(C,Nat.mul(D,L.pow2(1024n)))}

def positive(z: Nat,+D: Nat,+bias: Nat,dp: N.lt(0n,D),above: N.le(D,Nat.mul(z,L.pow2(bias)))) -> N.lt(0n,z):
  match z:
    case 0n: Empty.absurd(N.lt(0n,0n),N.lt_irrefl(0n)(N.lt_of_lt_of_le(0n,D,0n,dp,above)))
    case 1n+p: {==}

def certified(+base: Nat,+lim: Nat,+s: U32,+C: Nat,+D: Nat,+goal: F.F64,plan: Plan.GridPlan<base,lim,s,C,D,goal>,dp: N.lt(0n,D),
    +lower: N.le(D,Nat.mul(C,L.pow2(1075n))),upper: N.lt(C,Nat.mul(D,L.pow2(1024n)))) -> Prepared<base,lim,s,C,D,goal>:
  Certified{plan,positive(C,D,1075n,dp,lower),lower,upper}

def sized(+base: Nat,+lim: Nat,+s: U32,+C: Nat,+D: Nat,+goal: F.F64,+target: F.W2,+a: Nat,+q: Nat,+be: Nat,
    +center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    place: Plan.Position<C,D,a,q,be>,+finite: N.le(be,2046n),dp: N.lt(0n,D),nonzero: N.le(1n,Inc.decode(base,target)),
    emit: @+e: U32 -> {U32.to_nat(e) == Nat.add(4096n,be) : Nat} -> {Grid.packed(base,lim,s,e,target) == goal : F.F64},
    lo: N.le(1n,be),hi: N.lt(Nat.mul(C,L.pow2(q)),Band.edge(D,Nat.add(53n,a)))) -> Prepared<base,lim,s,C,D,goal>:
  (+low,+high) = inside
  +m = Inc.decode(base,target)
  +even = Grid.even(base,target)
  +x = Nat.mul(C,L.pow2(q))
  +d = Band.edge(D,a)
  +near = Bounds.at_least(even,m,C,D,a,q,nonzero,Transport.regular(even,m,x,d,Point.point_sigma(even,2n,1n,m,C,D,a,q,(low,high))))
  +far = Bounds.extent(a,q,be,53n,1075n,1024n,2046n,center,finite,{==})
  certified(base,lim,s,C,D,goal,Plan.GridPlan{target,a,q,be,center,(low,high),place,finite,emit},dp,
    Bounds.minimum(C,D,a,q,be,1075n,lo,center,near),Bounds.maximum(C,D,a,q,53n,1024n,far,hi))

def exact(+base: Nat,+lim: Nat,+s: U32,+C: Nat,+D: Nat,+goal: F.F64,plan: Plan.GridPlan<base,lim,s,C,D,goal>,dp: N.lt(0n,D),
    nonzero: N.le(1n,rank(base,lim,s,C,D,goal,plan))) -> Prepared<base,lim,s,C,D,goal>:
  match plan:
    case Plan.GridPlan{+m,+a,+q,+be,center,cell,Plan.Normal{Band.Band{lo,+hi},+above},finite,emit}:
      sized(base,lim,s,C,D,goal,m,a,q,be,center,cell,Plan.Normal{Band.Band{lo,hi},above},finite,dp,nonzero,emit,above,hi)
    case Plan.GridPlan{+m,+a,+q,+be,center,cell,Plan.Floor{+min,+hi},finite,emit}:
      sized(base,lim,s,C,D,goal,m,a,q,be,center,cell,Plan.Floor{min,hi},finite,dp,nonzero,emit,(%Equal.sym(Nat,be,1n,min) : N.le(1n,_); {==}),hi)
