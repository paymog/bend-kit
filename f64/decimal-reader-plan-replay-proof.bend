import Base
import ./f64.bend as F
import ./decimal-reader-ready-plan-proof.bend as Out
import ./decimal-reader-plan-magnitude-proof.bend as Magnitude
import ./decimal-reader-normalize-proof.bend as Normalize
import ./decimal-reader-fraction-proof.bend as Raw
import bend-mathlib@0.8.0.0/nat.bend as N

def replay(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+C: Nat,+D: Nat,+goal: F.F64,
    +cfg: Normalize.Constants<base,half,lim>,+dp: N.lt(0n,D),
    prepared: Magnitude.Prepared<base,lim,s,C,D,goal>) -> Raw.Replay(base,s,C,D,5235n,goal):
  Magnitude.Certified{plan,cp,min,upper} = prepared
  e => w => st => input => Normalize.exact(base,half,lim,s,C,D,goal,e,w,st,cfg,dp,cp,min,plan,input)

def prepared(+base: Nat,+lim: Nat,+s: U32,+C: Nat,+D: Nat,+goal: F.F64,dp: N.lt(0n,D),ready: Out.Ready<base,lim,s,C,D,goal>) ->
    Magnitude.Prepared<base,lim,s,C,D,goal>:
  Out.Built{plan,nonzero} = ready
  Magnitude.exact(base,lim,s,C,D,goal,plan,dp,nonzero)
