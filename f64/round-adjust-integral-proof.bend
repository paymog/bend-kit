import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./round-rank-proof.bend as R
import ./round-grid-proof.bend as G
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fixed_at(+a: U32, +b: U32, +e: Nat, +k: Nat, +q: Nat, exp: {M.exponent(a) == e : Nat},
    lo: N.le(1023n,e), h: N.le(Nat.sub(1075n,e),k), rank: {R.rank(F.F64{a,b}) == Nat.mul(q,L.pow2(k)) : Nat}) ->
    {M.truncate(F.F64{a,b}) == F.F64{a,b} : F.F64}:
  +v = {F.F64{a,b} : F.F64}
  +j = Nat.sub(1075n,e)
  +r = Nat.mul(q,L.pow2(Nat.sub(k,j)))
  %Equal.sym(Nat,M.exponent(a),e,exp) : {M.choose(Nat.is_lt(_,1023n),_,a,b) == v : F.F64}
  %Equal.sym(Bool,Nat.is_lt(e,1023n),False{},N.not_lt_of_le(1023n,e,lo)) : {M.choose(_,e,a,b) == v : F.F64}
  G.cut_fixed(j,r,a,b,G.multiple_down(j,k,q,R.rank(v),h,rank))

def fixed(+a: U32, +b: U32, +k: Nat, +q: Nat, lo: N.le(1023n,M.exponent(a)), h: N.le(Nat.sub(1075n,M.exponent(a)),k),
    rank: {R.rank(F.F64{a,b}) == Nat.mul(q,L.pow2(k)) : Nat}) ->
    {M.truncate(F.F64{a,b}) == F.F64{a,b} : F.F64}:
  fixed_at(a,b,M.exponent(a),k,q,{==},lo,h,rank)
