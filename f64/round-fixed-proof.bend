import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-proof.bend as T
import ./trunc-direction-proof.bend as D
import ./trunc-order-bits.bend as B
import ./compare-total-proof.bend as C
import bend-mathlib@0.8.0.0/nat.bend as N

def word_refl(w: U32) -> {U32.is_le(w,w) == True{} : Bool}:
  match w:
    case U32{+a}:
      Equal.cong(Cmp,Bool,Cmp.is_le,U32.cmp(U32{a},U32{a}),EQ{},B.cmp_refl(32n,a))

def sign_refl(s: Bool, +hi: U32, +lo: U32) -> {F.F64.lt.sign(s,s,hi,lo,hi,lo) == False{} : Bool}:
  match s:
    case True{}:
      D.mag_false(hi,lo,hi,lo,word_refl(hi),word_refl(lo))
    case False{}:
      D.mag_false(hi,lo,hi,lo,word_refl(hi),word_refl(lo))

def lt_refl(v: F.F64) -> {F.F64.is_lt(v,v) == False{} : Bool}:
  match v:
    case F.F64{+hi,+lo}:
      +na = F.F64.nan.bits(hi,lo)
      D.guards(na,na,hi,lo,hi,lo,sign_refl(D.neg(hi),hi,lo))

def unchanged(+v: F.F64, +fixed: {F.F64.trunc(v) == v : F.F64}) ->
    {F.F64.floor(v) == v : F.F64} & {F.F64.ceil(v) == v : F.F64}:
  %Equal.sym(F.F64,F.F64.trunc(v),v,fixed) : {F.floor.truncated(v,_) == v : F.F64} & {F.ceil.truncated(v,_) == v : F.F64}
  %Equal.sym(Bool,F.F64.is_lt(v,v),False{},lt_refl(v)) :
    {F.integral.adjust(_,v,F.F64.neg(F.F64.one())) == v : F.F64} & {F.integral.adjust(_,v,F.F64.one()) == v : F.F64}
  ({==},{==})

def not_small(+e: Nat, h: N.le(1075n,e)) -> {Nat.is_lt(e,1023n) == False{} : Bool}:
  N.not_lt_of_le(1023n,e,N.le_trans(1023n,1075n,e,{==},h))

def large_model(+hi: U32, +lo: U32, +h: N.le(1075n,M.exponent(hi))) -> {M.truncate(F.F64{hi,lo}) == F.F64{hi,lo} : F.F64}:
  +e = M.exponent(hi)
  %Equal.sym(Bool,Nat.is_lt(e,1023n),False{},not_small(e,h)) : {M.choose(_,e,hi,lo) == F.F64{hi,lo} : F.F64}
  Equal.sym(F.F64,F.F64{hi,lo},M.cut(Nat.sub(1075n,e),hi,lo),T.pieces_zero(hi,lo,Nat.sub(1075n,e),N.sub_eq_zero_of_le(1075n,e,h)))

def large(+hi: U32, +lo: U32, nn: {F.F64.is_nan(F.F64{hi,lo}) == False{} : Bool}, h: N.le(1075n,M.exponent(hi))) ->
    {F.F64.floor(F.F64{hi,lo}) == F.F64{hi,lo} : F.F64} & {F.F64.ceil(F.F64{hi,lo}) == F.F64{hi,lo} : F.F64}:
  +v = {F.F64{hi,lo} : F.F64}
  unchanged(v,Equal.trans(F.F64,F.F64.trunc(v),M.truncate(v),v,T.exact(v,nn),large_model(hi,lo,h)))
