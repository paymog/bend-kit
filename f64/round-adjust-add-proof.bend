import Base
import ./f64.bend as F
import ./round-unit-add-proof.bend as U
import ./round-unit-shift-proof.bend as A
import ./round-clz-proof.bend as C
import ./round-significand-proof.bend as S
import ./round-normal-proof.bend as P
import ./round-exponent-proof.bend as E
import ./trunc-direction-proof.bend as D
import ../bits/field-proof.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def adjusted(+a: U32, +b: U32) -> F.W4:
  +d = U32.to_nat(U32.sub(U32.add(U.exp_word(a),4096),5119))
  F.W4.add(F.W4{U.sig_word(a),b,0,0},A.aligned(Nat.is_lt(d,21n),d))

def normalize_pair(+a: U32, +b: U32, +s: U32, +e: U32, +w: F.W4, p: F.W4 & Bool, wp: {p == (w,False{}) : F.W4 & Bool}) ->
    {F.add.pair(True{},s,e,F.W4{a,b,0,0},p) == F.norm.go(F.Norm{s,e,F.W4.add(F.W4{a,b,0,0},w),False{}}) : F.F64}:
  %Equal.sym(F.W4 & Bool,p,(w,False{}),wp) : {F.add.pair(True{},s,e,F.W4{a,b,0,0},_) == F.norm.go(F.Norm{s,e,F.W4.add(F.W4{a,b,0,0},w),False{}}) : F.F64}
  {==}

def one_significand() -> {U32.to_nat(1048576) == L.pow2(20n) : Nat}:
  C.nat_of_equal(U32.shln(1,20n),1048576,L.pow2(20n),{==},B.shln_one_nat(20n,{==}))

def word_positive(+w: U32, +m: Nat, hm: N.lt(0n,m), h: N.le(m,U32.to_nat(w))) -> {U32.is_zero(w) == False{} : Bool}:
  P.nonzero(w,N.lt_of_lt_of_le(0n,m,U32.to_nat(w),hm,h))

def unpacked(+a: U32, +b: U32, +lo: N.le(1023n,U32.to_nat(U.exp_word(a))), +hi: N.lt(U32.to_nat(U.exp_word(a)),1075n),
    nz: {U32.is_zero(U.sig_word(a)) == False{} : Bool}, big: {U32.is_lt(U.sig_word(a),1048576) == False{} : Bool}) ->
    {F.F64.add(F.F64{a,b},U.step(D.neg(a))) == F.norm.go(F.Norm{F.u01(D.neg(a)),U32.add(U.exp_word(a),4096),adjusted(a,b),False{}}) : F.F64}:
  +e = U.exp_word(a)
  +ee = U32.add(e,4096)
  +w = U.sig_word(a)
  +d = U32.sub(ee,5119)
  +s = D.neg(a)
  +n = U32.to_nat(d)
  +v = A.aligned(Nat.is_lt(n,21n),n)
  Equal.trans(F.F64,F.F64.add(F.F64{a,b},U.step(s)),F.add.pair(True{},F.u01(s),ee,F.W4{w,b,0,0},A.unit_shift(n)),
    F.norm.go(F.Norm{F.u01(s),ee,adjusted(a,b),False{}}),
    U.from_normal(s,w,b,a,d,ee,U.normal_parts(a,b,s,E.below_inf(e,hi),E.lower_zero(e,lo),U.sign(a)),nz,big,E.bias_after_unit(e,lo,hi),{==},E.offset_room(e,lo,hi)),
    normalize_pair(w,b,F.u01(s),ee,v,A.unit_shift(n),{==}))

def with_bounds(+a: U32, +b: U32, lo: N.le(1023n,U32.to_nat(U.exp_word(a))), hi: N.lt(U32.to_nat(U.exp_word(a)),1075n),
    +m: Nat, +top: Nat, pos: N.lt(0n,m), cut: {U32.to_nat(1048576) == m : Nat},
    bounds: N.le(m,U32.to_nat(U.sig_word(a))) & N.lt(U32.to_nat(U.sig_word(a)),top)) ->
    {F.F64.add(F.F64{a,b},U.step(D.neg(a))) == F.norm.go(F.Norm{F.u01(D.neg(a)),U32.add(U.exp_word(a),4096),adjusted(a,b),False{}}) : F.F64}:
  (+lower,_) = bounds
  +w = U.sig_word(a)
  unpacked(a,b,lo,hi,word_positive(w,m,pos,lower),P.ge_cut(w,1048576,m,cut,lower))

def exact(+a: U32, +b: U32, lo: N.le(1023n,U32.to_nat(U.exp_word(a))), hi: N.lt(U32.to_nat(U.exp_word(a)),1075n)) ->
    {F.F64.add(F.F64{a,b},U.step(D.neg(a))) == F.norm.go(F.Norm{F.u01(D.neg(a)),U32.add(U.exp_word(a),4096),adjusted(a,b),False{}}) : F.F64}:
  with_bounds(a,b,lo,hi,L.pow2(20n),L.pow2(21n),B.pow2_pos(20n),one_significand(),S.sig_range(a))
