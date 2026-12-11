import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-order-bits.bend as B
import ./trunc-direction-proof.bend as D
import ./trunc-integral-proof.bend as I
import ./trunc-proof.bend as T
import ./round-bounds-proof.bend as Bounds
import ./compare-total-proof.bend as Order
import ./round-small-proof.bend as Small
import ./round-fixed-proof.bend as Fixed
import ./round-middle-trunc-proof.bend as Cut
import ./round-adjust-limbs-proof.bend as Limbs
import ./round-adjust-witness-proof.bend as W
import ./round-middle-bounds-proof.bend as Mid
import ./round-unit-add-proof.bend as U
import ./round-rank-proof.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

def LowerUpper(+x: F.F64) -> Type:
  Bounds.Bounded(x,F.F64.floor(x),F.F64.ceil(x))

def no_adjust(s: Bool, +a: U32, +b: U32, +c: U32, +d: U32,
    sa: {D.neg(a) == s : Bool}, sc: {D.neg(c) == s : Bool},
    ah: {U32.is_le(c,a) == True{} : Bool}, bh: {U32.is_le(d,b) == True{} : Bool}) ->
    {Bool.pick(Bool,s,F.F64.is_lt(F.F64{c,d},F.F64{a,b}),F.F64.is_lt(F.F64{a,b},F.F64{c,d})) == False{} : Bool}:
  match s:
    case False{}:
      D.guards(F.F64.nan.bits(a,b),F.F64.nan.bits(c,d),a,b,c,d,
        (%Equal.sym(Bool,D.neg(a),False{},sa) : {F.F64.lt.sign(_,D.neg(c),a,b,c,d) == False{} : Bool};
         %Equal.sym(Bool,D.neg(c),False{},sc) : {F.F64.lt.sign(False{},_,a,b,c,d) == False{} : Bool}; D.mag_false(a,b,c,d,ah,bh)))
    case True{}:
      D.guards(F.F64.nan.bits(c,d),F.F64.nan.bits(a,b),c,d,a,b,
        (%Equal.sym(Bool,D.neg(c),True{},sc) : {F.F64.lt.sign(_,D.neg(a),c,d,a,b) == False{} : Bool};
         %Equal.sym(Bool,D.neg(a),True{},sa) : {F.F64.lt.sign(True{},_,c,d,a,b) == False{} : Bool}; D.mag_false(a,b,c,d,ah,bh)))

def selected(s: Bool, +x: F.F64, +t: F.F64, eq: {F.F64.trunc(x) == t : F.F64},
    +nn: {F.F64.is_nan(x) == False{} : Bool}, +tn: {F.F64.is_nan(t) == False{} : Bool}, +ti: {M.truncate(t) == t : F.F64},
    +unchanged: {Bool.pick(Bool,s,F.F64.is_lt(t,x),F.F64.is_lt(x,t)) == False{} : Bool}, over: Mid.Adjusted(s,x,F.F64.add(t,U.step(s)))) -> LowerUpper(x):
  match s:
    case False{}:
      %Equal.sym(F.F64,F.F64.trunc(x),t,eq) : Bounds.Bounded(x,F.floor.truncated(x,_),F.ceil.truncated(x,_))
      %Equal.sym(Bool,F.F64.is_lt(x,t),False{},unchanged) : Bounds.Bounded(x,F.integral.adjust(_,t,Small.lower()),F.ceil.truncated(x,t))
      Bounds.join(x,t,F.ceil.truncated(x,t),(Order.of_not_reverse(t,x,tn,nn,unchanged),ti),
        Bounds.ceil_case(F.F64.is_lt(t,x),x,t,{==},nn,tn,ti,_ => over))
    case True{}:
      %Equal.sym(F.F64,F.F64.trunc(x),t,eq) : Bounds.Bounded(x,F.floor.truncated(x,_),F.ceil.truncated(x,_))
      %Equal.sym(Bool,F.F64.is_lt(t,x),False{},unchanged) : Bounds.Bounded(x,F.floor.truncated(x,t),F.integral.adjust(_,t,Small.upper()))
      Bounds.join(x,F.floor.truncated(x,t),t,Bounds.floor_case(F.F64.is_lt(x,t),x,t,{==},nn,tn,ti,_ => over),
        (Order.of_not_reverse(x,t,nn,tn,unchanged),ti))

def truncated_integral(+x: F.F64,+t: F.F64,tt: {F.F64.trunc(x) == t : F.F64},
    nn: {F.F64.is_nan(x) == False{} : Bool}) -> {M.truncate(t) == t : F.F64}:
  %tt : {M.truncate(_) == _ : F.F64}
  I.integral(x,nn)

def exact_mid(+a: U32, +b: U32, +nn: {F.F64.is_nan(F.F64{a,b}) == False{} : Bool}, +lo: N.le(1023n,M.exponent(a)), +hi: N.lt(M.exponent(a),1075n)) ->
    LowerUpper(F.F64{a,b}):
  +x = {F.F64{a,b} : F.F64}
  +k = Cut.width(a)
  +c = B.trim_word(Nat.sub(k,32n),a)
  +d = B.trim_word(k,b)
  +t = {F.F64{c,d} : F.F64}
  +neg = D.neg(c)
  +ss = Cut.sign_same(a,lo)
  +sign = Equal.sym(Bool,neg,D.neg(a),ss)
  +ei = Cut.exp_same(a,lo)
  +en = Equal.cong(U32,Nat,U32.to_nat,U.exp_word(c),U.exp_word(a),ei)
  +out = F.F64.add(t,U.step(neg))
  wit : W.Witness(neg,M.exponent(a),R.target(k,x),out) = (%en : W.Witness(neg,_,R.target(k,x),out); Limbs.exact(a,b,lo,hi))
  +tt = Cut.trunc(a,b,nn,lo)
  +tn = Cut.no_nan(c,d,(%Equal.sym(Nat,M.exponent(c),M.exponent(a),en) : N.lt(_,1075n); hi))
  +ti = truncated_integral(x,t,tt,nn)
  selected(neg,x,t,tt,nn,tn,ti,no_adjust(neg,a,b,c,d,sign,{==},B.trim_le(Nat.sub(k,32n),a),B.trim_le(k,b)),
    Mid.with_witness(neg,a,b,out,sign,lo,nn,wit))

def combine(+x: F.F64, +f: F.F64, +c: F.F64, b: {F.F64.is_le(f,x) == True{} : Bool} & {F.F64.is_le(x,c) == True{} : Bool},
    i: {M.truncate(f) == f : F.F64} & {M.truncate(c) == c : F.F64}) -> Bounds.Bounded(x,f,c):
  (a,b1) = b
  (c0,d) = i
  (a,(b1,(c0,d)))

def large(+a: U32, +b: U32, +nn: {F.F64.is_nan(F.F64{a,b}) == False{} : Bool}, +h: N.le(1075n,M.exponent(a)),
    eq: {F.F64.floor(F.F64{a,b}) == F.F64{a,b} : F.F64} & {F.F64.ceil(F.F64{a,b}) == F.F64{a,b} : F.F64}) -> LowerUpper(F.F64{a,b}):
  (ef,ec) = eq
  +x = {F.F64{a,b} : F.F64}
  %Equal.sym(F.F64,F.F64.floor(x),x,ef) : Bounds.Bounded(x,_,F.F64.ceil(x))
  %Equal.sym(F.F64,F.F64.ceil(x),x,ec) : Bounds.Bounded(x,x,_)
  +le = Order.of_not_reverse(x,x,nn,nn,Fixed.lt_refl(x))
  +i = Fixed.large_model(a,b,h)
  (le,(le,(i,i)))

def normal(go: Bool, +a: U32, +b: U32, +nn: {F.F64.is_nan(F.F64{a,b}) == False{} : Bool}, lo: N.le(1023n,M.exponent(a)),
    h: {Nat.is_lt(M.exponent(a),1075n) == go : Bool}) -> LowerUpper(F.F64{a,b}):
  match go:
    case True{}: exact_mid(a,b,nn,lo,h)
    case False{}:
      +ge = N.le_of_not_lt(M.exponent(a),1075n,h)
      large(a,b,nn,ge,Fixed.large(a,b,nn,ge))

def all_cases(small: Bool, +a: U32, +b: U32, +nn: {F.F64.is_nan(F.F64{a,b}) == False{} : Bool},
    +h: {Nat.is_lt(M.exponent(a),1023n) == small : Bool}) -> LowerUpper(F.F64{a,b}):
  match small:
    case True{}:
      +x = {F.F64{a,b} : F.F64}
      combine(x,F.F64.floor(x),F.F64.ceil(x),Small.bounds(a,b,nn,h),Small.integral(a,b,nn,h))
    case False{}:
      normal(Nat.is_lt(M.exponent(a),1075n),a,b,nn,N.le_of_not_lt(M.exponent(a),1023n,h),{==})

def exact(x: F.F64, nn: {F.F64.is_nan(x) == False{} : Bool}) -> LowerUpper(x):
  match x:
    case F.F64{+a,+b}:
      all_cases(Nat.is_lt(M.exponent(a),1023n),a,b,nn,{==})
