import Base
import ./f64.bend as F
import ./trunc-proof.bend as T
import ./decimal-cache-edge-check-proof.bend as Check
import ../bytes/append-proof.bend as U

def same_words(+a: U32,+b: U32,+c: U32,+d: U32,
    bits: {U32.is_eq(a,c) == True{} : Bool} & {U32.is_eq(b,d) == True{} : Bool}) -> {F.F64{a,b} == F.F64{c,d} : F.F64}:
  (h,l) = bits
  Equal.trans(F.F64,F.F64{a,b},F.F64{c,b},F.F64{c,d},
    Equal.cong(U32,F.F64,x => F.F64{x,b},a,c,U.u32_eq_true(a,c,h)),
    Equal.cong(U32,F.F64,x => F.F64{c,x},b,d,U.u32_eq_true(b,d,l)))

def equal_case(na: Bool,nb: Bool,za: Bool,zb: Bool,+a: U32,+b: U32,+c: U32,+d: U32,
    n: {F.F64.eq.nan(na,nb,a,b,c,d) == True{} : Bool},za_eq: {F.F64.zero.bits(a,b) == za : Bool},
    zb_eq: {F.F64.zero.bits(c,d) == zb : Bool},nz: {F.F64.zero.bits(c,d) == False{} : Bool}) -> {F.F64{a,b} == F.F64{c,d} : F.F64}:
  match na nb za zb:
    case True{} _ _ _:
      Empty.absurd({F.F64{a,b} == F.F64{c,d} : F.F64},T.false_true(n))
    case False{} True{} _ _:
      Empty.absurd({F.F64{a,b} == F.F64{c,d} : F.F64},T.false_true(n))
    case False{} False{} _ True{}:
      Empty.absurd({F.F64{a,b} == F.F64{c,d} : F.F64},T.false_true(Equal.trans(Bool,False{},F.F64.zero.bits(c,d),True{},Equal.sym(Bool,F.F64.zero.bits(c,d),False{},nz),zb_eq)))
    case False{} False{} True{} False{}:
      +no : {F.F64.eq.zero(True{},False{},a,b,c,d) == True{} : Bool} = (
        %za_eq : {F.F64.eq.zero(_,False{},a,b,c,d) == True{} : Bool};
        %zb_eq : {F.F64.eq.zero(F.F64.zero.bits(a,b),_,a,b,c,d) == True{} : Bool}; n)
      Empty.absurd({F.F64{a,b} == F.F64{c,d} : F.F64},T.false_true(no))
    case False{} False{} False{} False{}:
      bits : {F.F64.eq.bits(a,b,c,d) == True{} : Bool} = (
        %za_eq : {F.F64.eq.zero(_,False{},a,b,c,d) == True{} : Bool};
        %zb_eq : {F.F64.eq.zero(F.F64.zero.bits(a,b),_,a,b,c,d) == True{} : Bool}; n)
      same_words(a,b,c,d,Check.both(U32.is_eq(a,c),U32.is_eq(b,d),bits))

def nonzero_equal(a: F.F64,b: F.F64,test: {F.F64.is_eq(a,b) == True{} : Bool},nz: {F.F64.is_zero(b) == False{} : Bool}) -> {a == b : F.F64}:
  match a b:
    case F.F64{+ah,+al} F.F64{+bh,+bl}:
      equal_case(F.F64.nan.bits(ah,al),F.F64.nan.bits(bh,bl),F.F64.zero.bits(ah,al),F.F64.zero.bits(bh,bl),ah,al,bh,bl,test,{==},{==},nz)

type One<-lo: F.F64,-hi: F.F64,-goal: F.F64> is Data:
  Low{exact: {lo == goal : F.F64}}
  High{exact: {hi == goal : F.F64}}

def from_agreement(+lo: F.F64,+hi: F.F64,+goal: F.F64,one: One<lo,hi,goal>,test: {F.F64.is_eq(lo,hi) == True{} : Bool},
    nz: {F.F64.is_zero(goal) == False{} : Bool}) -> {lo == goal : F.F64}:
  match one:
    case Low{eq}: eq
    case High{eq}:
      +p = Equal.trans(Bool,F.F64.is_eq(lo,goal),F.F64.is_eq(lo,hi),True{},
        Equal.cong(F.F64,Bool,v => F.F64.is_eq(lo,v),goal,hi,Equal.sym(F.F64,hi,goal,eq)),test)
      nonzero_equal(lo,goal,p,nz)

type Accepted<-value: Maybe<&2,F.F64>,-goal: F.F64> is Data:
  Rejected{exact: {value == None{} : Maybe<&2,F.F64>}}
  Match{exact: {value == Some{goal} : Maybe<&2,F.F64>}}

def accepted(same: Bool,+lo: F.F64,+hi: F.F64,+goal: F.F64,one: One<lo,hi,goal>,test: {F.F64.is_eq(lo,hi) == same : Bool},
    nz: {F.F64.is_zero(goal) == False{} : Bool}) -> Accepted<F.Fast.read.same(same,lo),goal>:
  match same:
    case False{}: Rejected{{==}}
    case True{}: Match{Equal.cong(F.F64,Maybe<&2,F.F64>,v => Some{v},lo,goal,from_agreement(lo,hi,goal,one,test,nz))}

def rounded(+s: U32,+e: U32,+w: F.W4,+flag: Bool,+goal: F.F64,
    one: One<F.under(s,e,w,False{}),F.under(s,e,F.W4.add(w,F.W4{0,0,0,2}),False{}),goal>,
    nz: {F.F64.is_zero(goal) == False{} : Bool}) -> Accepted<F.Fast.read.round(s,e,F.Cached{w,flag}),goal>:
  +lo = F.under(s,e,w,False{})
  +hi = F.under(s,e,F.W4.add(w,F.W4{0,0,0,2}),False{})
  accepted(F.F64.is_eq(lo,hi),lo,hi,goal,one,{==},nz)
