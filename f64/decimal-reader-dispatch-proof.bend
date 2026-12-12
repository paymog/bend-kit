import Base
import ./f64.bend as F
import ./decimal-reader-cutoff-proof.bend as Guard

def pos(+s: U32,+d: List<&2,U32>,+eb: U32) -> F.F64:
  +e = (eb - 1073741824 : U32)
  F.Rd.pos(s,F.Big.times(U32.to_nat(e),5,d),e)

def neg(+s: U32,+d: List<&2,U32>,+eb: U32) -> F.F64:
  F.Rd.neg(s,d,(1073741824 - eb : U32))

def at_exp(positive: Bool,+s: U32,+d: List<&2,U32>,+eb: U32,+goal: F.F64,
    +test: {U32.is_ge(eb,1073741824) == positive : Bool},
    p: {U32.is_ge(eb,1073741824) == True{} : Bool} -> {pos(s,d,eb) == goal : F.F64},
    n: {U32.is_ge(eb,1073741824) == False{} : Bool} -> {neg(s,d,eb) == goal : F.F64}) ->
    {F.Rd.value.slow.exp(positive,s,d,eb) == goal : F.F64}:
  match positive:
    case True{}: p(test)
    case False{}: n(test)

def at_high(+s: U32,+d: List<&2,U32>,+t: U32,+eb: U32,+goal: F.F64,
    test: {U32.is_gt(t,1073742134) == False{} : Bool},proof: {F.Rd.value.slow.exp(U32.is_ge(eb,1073741824),s,d,eb) == goal : F.F64}) ->
    {F.Rd.value.slow.high(U32.is_gt(t,1073742134),s,d,eb) == goal : F.F64}:
  %Equal.sym(Bool,U32.is_gt(t,1073742134),False{},test) : {F.Rd.value.slow.high(_,s,d,eb) == goal : F.F64}
  proof

def at_low(+s: U32,+d: List<&2,U32>,+t: U32,+eb: U32,+goal: F.F64,
    test: {U32.is_lt(t,1073741500) == False{} : Bool},proof: {F.Rd.value.slow.high(U32.is_gt(t,1073742134),s,d,eb) == goal : F.F64}) ->
    {F.Rd.value.slow.low(U32.is_lt(t,1073741500),s,d,t,eb) == goal : F.F64}:
  %Equal.sym(Bool,U32.is_lt(t,1073741500),False{},test) : {F.Rd.value.slow.low(_,s,d,t,eb) == goal : F.F64}
  proof

def at_nz(+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,
    test: {Bool.not(F.Big.any(d)) == False{} : Bool},
    proof: {F.Rd.value.slow.low(U32.is_lt(U32.add(nd,eb),1073741500),s,d,U32.add(nd,eb),eb) == goal : F.F64}) ->
    {F.Rd.value.pick(None{},s,d,nd,eb) == goal : F.F64}:
  %Equal.sym(Bool,Bool.not(F.Big.any(d)),False{},test) : {F.Rd.value.slow.nz(_,s,d,nd,eb) == goal : F.F64}
  proof

def slow(+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,proof: Guard.Guards<d,nd,eb,1073741500,1073742134>,
    p: {U32.is_ge(eb,1073741824) == True{} : Bool} -> {pos(s,d,eb) == goal : F.F64},
    n: {U32.is_ge(eb,1073741824) == False{} : Bool} -> {neg(s,d,eb) == goal : F.F64}) ->
    {F.Rd.value.pick(None{},s,d,nd,eb) == goal : F.F64}:
  Guard.Guards{nz,below,above} = proof
  +t = U32.add(nd,eb)
  at_nz(s,d,nd,eb,goal,nz,at_low(s,d,t,eb,goal,below,at_high(s,d,t,eb,goal,above,at_exp(U32.is_ge(eb,1073741824),s,d,eb,goal,{==},p,n))))

def selected(+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,
    guard: Guard.Guards<d,nd,eb,1073741500,1073742134>,
    value: {F.Rd.value.slow.exp(U32.is_ge(eb,1073741824),s,d,eb) == goal : F.F64}) ->
    {F.Rd.value.pick(None{},s,d,nd,eb) == goal : F.F64}:
  Guard.Guards{nz,below,above} = guard
  +t = U32.add(nd,eb)
  at_nz(s,d,nd,eb,goal,nz,at_low(s,d,t,eb,goal,below,at_high(s,d,t,eb,goal,above,value)))
