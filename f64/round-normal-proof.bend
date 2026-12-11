import Base
import ./f64.bend as F
import ./round-clz-proof.bend as C
import ./trunc-proof.bend as T
import ../bits/field-proof.bend as W
import ../bits/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def packed(+s: U32, +e: U32, +a: U32, +b: U32,
    zeros: {U32.is_zero(a) == False{} : Bool}, normal: {U32.is_lt(a,1048576) == False{} : Bool},
    finite: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}) ->
    {F.round.pack(s,e,a,b) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}:
  %Equal.sym(Bool,U32.is_ge(U32.sub(e,4096),2047),False{},finite) :
    {F.round.inf(_,s,e,a,b) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  %Equal.sym(Bool,U32.is_zero(a),False{},zeros) :
    {F.round.zero(_,U32.is_zero(b),s,e,a,b) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  %Equal.sym(Bool,U32.is_lt(a,1048576),False{},normal) :
    {F.round.sub(_,s,U32.sub(e,4096),a,b) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  {==}

def retained(+s: U32, +e: U32, +a: U32, +b: U32,
    zeros: {U32.is_zero(a) == False{} : Bool}, normal: {U32.is_lt(a,1048576) == False{} : Bool},
    mask: {U32.and(a,2097151) == a : U32}, finite: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}) ->
    {F.round.go(s,e,F.W4{a,b,0,0},False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}:
  %Equal.sym(U32,U32.and(a,2097151),a,mask) : {F.round.sig(s,e,_,b,0,0,False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  packed(s,e,a,b,zeros,normal,finite)

def positive_nz(+a: U32, +b: U32, h: {U32.is_zero(a) == False{} : Bool}) -> {F.W4.nz(F.W4{a,b,0,0}) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_zero(a),False{},h) : {Bool.not(Bool.and(Bool.and(_,U32.is_zero(b)),True{})) == True{} : Bool}
  {==}

def already_aligned(+s: U32, +e: U32, +a: U32, +b: U32,
    +zeros: {U32.is_zero(a) == False{} : Bool}, normal: {U32.is_lt(a,1048576) == False{} : Bool},
    top: {F.clz(a) == 11 : U32}, mask: {U32.and(a,2097151) == a : U32}, finite: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}) ->
    {F.norm.go(F.Norm{s,e,F.W4{a,b,0,0},False{}}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}:
  +w = {F.W4{a,b,0,0} : F.W4}
  %Equal.sym(Bool,F.W4.nz(w),True{},positive_nz(a,b,zeros)) :
    {F.norm.z(_,s,e,w,False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  %Equal.sym(Bool,U32.is_zero(a),False{},zeros) :
    {F.norm.top(F.W4.msb.a(_,a,b,0,0),s,e,w,False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  %Equal.sym(U32,F.clz(a),11,top) :
    {F.norm.top(Some{U32.sub(127,_)},s,e,w,False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  retained(s,e,a,b,zeros,normal,mask,finite)

def carry_align(+s: U32, +e: U32, finite: {U32.is_ge(U32.sub(U32.add(e,1),4096),2047) == False{} : Bool}) ->
    {F.norm.go(F.Norm{s,e,F.W4{2097152,0,0,0},False{}}) == F.F64.pack(s,U32.sub(U32.add(e,1),4096),1048576,0) : F.F64}:
  packed(s,U32.add(e,1),1048576,0,{==},{==},finite)

def pos_nonzero(n: Nat, positive: N.lt(0n,n)) -> {Nat.is_eq(n,0n) == False{} : Bool}:
  match n:
    case 0n:
      Empty.absurd({True{} == False{} : Bool},T.false_true(positive))
    case 1n+p:
      {==}

def nonzero(+w: U32, h: N.lt(0n,U32.to_nat(w))) -> {U32.is_zero(w) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_zero(w),Nat.is_eq(U32.to_nat(w),0n),L.u32_is_eq_nat(w,0)) : {_ == False{} : Bool}
  pos_nonzero(U32.to_nat(w),h)

def ge_cut(+w: U32, +cut: U32, +min: Nat, e: {U32.to_nat(cut) == min : Nat}, h: N.le(min,U32.to_nat(w))) ->
    {U32.is_lt(w,cut) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(w,cut),Nat.is_lt(U32.to_nat(w),U32.to_nat(cut)),L.u32_is_lt_nat(w,cut)) : {_ == False{} : Bool}
  %Equal.sym(Nat,U32.to_nat(cut),min,e) : {Nat.is_lt(U32.to_nat(w),_) == False{} : Bool}
  N.not_lt_of_le(min,U32.to_nat(w),h)

def select_width(+a: Nat, +from: Nat, +to: Nat, e: {from == to : Nat}, h: N.lt(a,L.pow2(from))) -> N.lt(a,L.pow2(to)):
  %e : N.lt(a,L.pow2(_))
  h

def mask_21(+a: U32, h: N.lt(U32.to_nat(a),L.pow2(21n))) -> {U32.and(a,2097151) == a : U32}:
  %Equal.sym(U32,2097151,Bits.mask(21),{==}) : {U32.and(a,_) == a : U32}
  W.and_mask_small(a,21,{==},select_width(U32.to_nat(a),21n,U32.to_nat(21),{==},h))

def exact_pack(+s: U32, +e: U32, +a: U32, +b: U32,
    +lo: N.le(L.pow2(20n),U32.to_nat(a)), +hi: N.lt(U32.to_nat(a),L.pow2(21n)),
    finite: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}) ->
    {F.norm.go(F.Norm{s,e,F.W4{a,b,0,0},False{}}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}:
  +cut = C.nat_of_equal(U32.shln(1,20n),1048576,L.pow2(20n),{==},W.shln_one_nat(20n,{==}))
  +pos = N.lt_of_lt_of_le(0n,L.pow2(20n),U32.to_nat(a),W.pow2_pos(20n),lo)
  already_aligned(s,e,a,b,nonzero(a,pos),ge_cut(a,1048576,L.pow2(20n),cut,lo),C.normal(a,lo,hi),mask_21(a,hi),finite)
