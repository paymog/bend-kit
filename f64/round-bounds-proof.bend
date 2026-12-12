import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./compare-total-proof.bend as C
import ./round-small-proof.bend as S

def Bounded(+x: F.F64, +lo: F.F64, +hi: F.F64) -> Type:
  {F.F64.is_le(lo,x) == True{} : Bool} & {F.F64.is_le(x,hi) == True{} : Bool} &
  {M.truncate(lo) == lo : F.F64} & {M.truncate(hi) == hi : F.F64}

def Lower(+x: F.F64, +v: F.F64) -> Type:
  {F.F64.is_le(v,x) == True{} : Bool} & {M.truncate(v) == v : F.F64}

def Upper(+x: F.F64, +v: F.F64) -> Type:
  {F.F64.is_le(x,v) == True{} : Bool} & {M.truncate(v) == v : F.F64}

def floor_case(run: Bool, +x: F.F64, +t: F.F64, eq: {F.F64.is_lt(x,t) == run : Bool},
    nn: {F.F64.is_nan(x) == False{} : Bool}, tn: {F.F64.is_nan(t) == False{} : Bool}, ti: {M.truncate(t) == t : F.F64},
    adj: ({F.F64.is_lt(x,t) == True{} : Bool} -> Lower(x,F.F64.add(t,S.lower())))) ->
    Lower(x,F.integral.adjust(run,t,S.lower())):
  match run:
    case False{}:
      (C.of_not_reverse(t,x,tn,nn,eq),ti)
    case True{}:
      adj(eq)

def ceil_case(run: Bool, +x: F.F64, +t: F.F64, eq: {F.F64.is_lt(t,x) == run : Bool},
    nn: {F.F64.is_nan(x) == False{} : Bool}, tn: {F.F64.is_nan(t) == False{} : Bool}, ti: {M.truncate(t) == t : F.F64},
    adj: ({F.F64.is_lt(t,x) == True{} : Bool} -> Upper(x,F.F64.add(t,S.upper())))) ->
    Upper(x,F.integral.adjust(run,t,S.upper())):
  match run:
    case False{}:
      (C.of_not_reverse(x,t,nn,tn,eq),ti)
    case True{}:
      adj(eq)

def join(+x: F.F64, +lo: F.F64, +hi: F.F64, l: Lower(x,lo), h: Upper(x,hi)) -> Bounded(x,lo,hi):
  (le, li) = l
  (he, hi_fixed) = h
  (le,(he,(li,hi_fixed)))

def from_adjustment(+x: F.F64, +t: F.F64, tt: {F.F64.trunc(x) == t : F.F64},
    +nn: {F.F64.is_nan(x) == False{} : Bool}, +tn: {F.F64.is_nan(t) == False{} : Bool}, +ti: {M.truncate(t) == t : F.F64},
    down: ({F.F64.is_lt(x,t) == True{} : Bool} -> Lower(x,F.F64.add(t,S.lower()))),
    up: ({F.F64.is_lt(t,x) == True{} : Bool} -> Upper(x,F.F64.add(t,S.upper())))) ->
    Bounded(x,F.F64.floor(x),F.F64.ceil(x)):
  %Equal.sym(F.F64,F.F64.trunc(x),t,tt) : Bounded(x,F.floor.truncated(x,_),F.ceil.truncated(x,_))
  join(x,F.floor.truncated(x,t),F.ceil.truncated(x,t),
    floor_case(F.F64.is_lt(x,t),x,t,{==},nn,tn,ti,down),ceil_case(F.F64.is_lt(t,x),x,t,{==},nn,tn,ti,up))
