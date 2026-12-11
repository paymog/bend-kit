import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-direction-proof.bend as D
import ./round-rank-proof.bend as R
import ./round-adjust-witness-proof.bend as W
import ./round-adjust-order-proof.bend as O
import ./round-adjust-integral-proof.bend as I
import ./round-middle-trunc-proof.bend as T
import ./round-bounds-proof.bend as Bounds
import ./round-exponent-proof.bend as E
import ../bits/field-proof.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def no_nan_output(+a: U32, +b: U32, h: N.lt(M.exponent(a),1076n)) -> {F.F64.is_nan(F.F64{a,b}) == False{} : Bool}:
  +e = U32.and(U32.shrn(a,20n),2047)
  %Equal.sym(Bool,U32.is_eq(e,2047),False{},E.eq_false(e,2047,N.lt_trans(U32.to_nat(e),1076n,2047n,h,{==}))) :
    {Bool.and(_,Bool.not(Bool.and(U32.is_zero(U32.and(a,1048575)),U32.is_zero(b)))) == False{} : Bool}
  {==}

def finish_fixed(+a: U32, +c: U32, +d: U32, low: N.le(1023n,M.exponent(a)),
    +h: N.le(M.exponent(a),M.exponent(c)), +q: Nat, rank: {R.rank(F.F64{c,d}) == Nat.mul(q,L.pow2(T.width(a))) : Nat}) ->
    {M.truncate(F.F64{c,d}) == F.F64{c,d} : F.F64}:
  +e = M.exponent(a)
  +u = M.exponent(c)
  I.fixed(c,d,T.width(a),q,N.le_trans(1023n,e,u,low,h),N.sub_le_sub_left(e,u,h,1075n),rank)

def Adjusted(s: Bool, +x: F.F64, +y: F.F64) -> Type:
  match s:
    case False{}: Bounds.Upper(x,y)
    case True{}: Bounds.Lower(x,y)
def next_order(+x: F.F64, +y: F.F64, +k: Nat, eq: {R.rank(y) == R.target(k,x) : Nat}) -> N.lt(R.rank(x),R.rank(y)):
  %Equal.sym(Nat,R.rank(y),R.target(k,x),eq) : N.lt(R.rank(x),_)
  R.before_next(k,x)


def with_witness(s: Bool, +a: U32, +b: U32, y: F.F64, s0: {D.neg(a) == s : Bool},
    low: N.le(1023n,M.exponent(a)), nn: {F.F64.is_nan(F.F64{a,b}) == False{} : Bool},
    wit: W.Witness(s,M.exponent(a),R.target(T.width(a),F.F64{a,b}),y)) -> Adjusted(s,F.F64{a,b},y):
  match s y:
    case False{} F.F64{+c,+d}:
      (+rank,(sy,(el,eh))) = wit
      +x = {F.F64{a,b} : F.F64}
      +k = T.width(a)
      +q : Nat = 1n+B.high(64n,k,R.packed(x))
      (O.positive(a,b,c,d,s0,sy,nn,no_nan_output(c,d,eh),next_order(x,F.F64{c,d},k,rank)),
        finish_fixed(a,c,d,low,el,q,rank))
    case True{} F.F64{+c,+d}:
      (+rank,(sy,(el,eh))) = wit
      +x = {F.F64{a,b} : F.F64}
      +k = T.width(a)
      +q : Nat = 1n+B.high(64n,k,R.packed(x))
      (O.negative(a,b,c,d,s0,sy,nn,no_nan_output(c,d,eh),next_order(x,F.F64{c,d},k,rank)),
        finish_fixed(a,c,d,low,el,q,rank))
