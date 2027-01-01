import Base
import ./f64.bend as F
import ./decimal-reader-plan-proof.bend as Plan
import ./decimal-reader-plan-magnitude-proof.bend as Magnitude
import bend-mathlib@0.8.0.0/nat.bend as N

type Ready<-base: Nat,-lim: Nat,-s: U32,-C: Nat,-D: Nat,-goal: F.F64> is Type:
  Built{plan: Plan.GridPlan<base,lim,s,C,D,goal>,rank: N.le(1n,Magnitude.rank(base,lim,s,C,D,goal,plan))}
