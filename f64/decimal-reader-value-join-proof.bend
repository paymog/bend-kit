import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-cache-edges.bend as E
import ./decimal-reader-fast-accept-proof.bend as A

def elig(+nd: U32,+eb: U32) -> Bool:
  Bool.and(Bool.and(U32.is_gt(nd,0),U32.is_le(nd,19)),Bool.and(U32.is_ge(eb,1073741474),U32.is_le(eb,1073742174)))

def power(+s: U32,+d: List<&2,U32>,p: P.Power,+goal: F.F64,
    certificate: A.Accepted<F.Fast.read.round(s,U32.add(E.exp(p),3251),F.Fast.mul(F.Fast.low(F.Big.w4(d)),p)),goal>) ->
    A.Accepted<F.Fast.read.power(s,d,p),goal>:
  match p:
    case P.Power{a,b,c,e,k,flag}: certificate

def fast(ok: Bool,+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,
    supported: {elig(nd,eb) == True{} : Bool} -> A.Accepted<F.Fast.read.power(s,d,P.get(U32.sub(eb,1073741474))),goal>,
    proof: {elig(nd,eb) == ok : Bool}) -> A.Accepted<F.Fast.read(ok,s,d,eb),goal>:
  match ok:
    case False{}: A.Rejected{{==}}
    case True{}: supported(proof)

def select(+try: Maybe<&2,F.F64>,+goal: F.F64,-pick: Maybe<&2,F.F64> -> F.F64,
    fast: A.Accepted<try,goal>,none: Unit -> {pick(None{}) == goal : F.F64},some: {pick(Some{goal}) == goal : F.F64}) ->
    {pick(try) == goal : F.F64}:
  match fast:
    case A.Rejected{eq}:
      %Equal.sym(Maybe<&2,F.F64>,try,None{},eq) : {pick(_) == goal : F.F64}
      none(Unit{})
    case A.Match{eq}:
      %Equal.sym(Maybe<&2,F.F64>,try,Some{goal},eq) : {pick(_) == goal : F.F64}
      some

def picked(+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+try: Maybe<&2,F.F64>,+goal: F.F64,
    fast: A.Accepted<try,goal>,slow: Unit -> {F.Rd.value.pick(None{},s,d,nd,eb) == goal : F.F64}) -> {F.Rd.value.pick(try,s,d,nd,eb) == goal : F.F64}:
  select(try,goal,v => F.Rd.value.pick(v,s,d,nd,eb),fast,slow,{==})

def exact(+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,
    fast: A.Accepted<F.Fast.read(elig(nd,eb),s,d,eb),goal>,slow: Unit -> {F.Rd.value.pick(None{},s,d,nd,eb) == goal : F.F64}) ->
    {F.Rd.value(s,d,nd,eb) == goal : F.F64}:
  picked(s,d,nd,eb,F.Fast.read(elig(nd,eb),s,d,eb),goal,fast,slow)
