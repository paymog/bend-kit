import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-proof.bend as T
import ./trunc-integral-proof.bend as I
import ./trunc-order-bits.bend as B
import ./round-unit-add-proof.bend as U
import ./round-exponent-proof.bend as E
import bend-mathlib@0.8.0.0/nat.bend as N

def width(+a: U32) -> Nat:
  Nat.sub(1075n,M.exponent(a))

def cut_short(+a: U32, h: N.le(1023n,M.exponent(a))) -> N.le(width(a),52n):
  N.sub_le_sub_left(1023n,M.exponent(a),h,1075n)

def high_short(+a: U32, h: N.le(1023n,M.exponent(a))) -> N.le(Nat.sub(width(a),32n),20n):
  N.sub_le_sub_right(width(a),52n,cut_short(a,h),32n)

def cut_prefix(+a: U32, h: N.le(1023n,M.exponent(a))) ->
    {U32.shrn(B.trim_word(Nat.sub(width(a),32n),a),20n) == U32.shrn(a,20n) : U32}:
  I.shift_trim(20n,Nat.sub(width(a),32n),a,high_short(a,h))

def exp_same(+a: U32, +h: N.le(1023n,M.exponent(a))) ->
    {U.exp_word(B.trim_word(Nat.sub(width(a),32n),a)) == U.exp_word(a) : U32}:
  +b = B.trim_word(Nat.sub(width(a),32n),a)
  Equal.cong(U32,U32,w => U32.and(w,2047),U32.shrn(b,20n),U32.shrn(a,20n),cut_prefix(a,h))

def sign_same(+a: U32, h: N.le(1023n,M.exponent(a))) ->
    {U32.is_ge(B.trim_word(Nat.sub(width(a),32n),a),2147483648) == U32.is_ge(a,2147483648) : Bool}:
  +k = Nat.sub(width(a),32n)
  B.sign_keep(k,a,N.le_trans(k,20n,31n,high_short(a,h),{==}))

def trunc(+a: U32, +b: U32, nn: {F.F64.is_nan(F.F64{a,b}) == False{} : Bool}, h: N.le(1023n,M.exponent(a))) ->
    {F.F64.trunc(F.F64{a,b}) == M.cut(width(a),a,b) : F.F64}:
  +x = {F.F64{a,b} : F.F64}
  +e = M.exponent(a)
  %Equal.sym(F.F64,F.F64.trunc(x),M.truncate(x),T.exact(x,nn)) : {_ == M.cut(width(a),a,b) : F.F64}
  %Equal.sym(Bool,Nat.is_lt(e,1023n),False{},N.not_lt_of_le(1023n,e,h)) : {M.choose(_,e,a,b) == M.cut(width(a),a,b) : F.F64}
  {==}

def no_nan(+a: U32, +b: U32, h: N.lt(M.exponent(a),1075n)) -> {F.F64.is_nan(F.F64{a,b}) == False{} : Bool}:
  +e = U.exp_word(a)
  %Equal.sym(Bool,U32.is_eq(e,2047),False{},E.below_inf(e,h)) :
    {Bool.and(_,Bool.not(Bool.and(U32.is_zero(U32.and(a,1048575)),U32.is_zero(b)))) == False{} : Bool}
  {==}
