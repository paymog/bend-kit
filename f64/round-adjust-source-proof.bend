import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-direction-proof.bend as D
import ./round-unit-add-proof.bend as U
import ./round-rank-proof.bend as R
import ./round-significand-proof.bend as S
import ./round-packed-value-proof.bend as V
import ./round-exponent-proof.bend as E
import ./high-order-proof.bend as H
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def distance(+e: U32) -> Nat:
  U32.to_nat(U32.sub(U32.add(e,4096),5119))

def shift_width(+e: U32, +lo: N.le(1023n,U32.to_nat(e)), hi: N.lt(U32.to_nat(e),1075n)) ->
    {Nat.sub(52n,distance(e)) == Nat.sub(1075n,U32.to_nat(e)) : Nat}:
  +n = U32.to_nat(e)
  %Equal.sym(Nat,distance(e),Nat.sub(n,1023n),E.offset(e,lo,hi)) : {Nat.sub(52n,_) == Nat.sub(1075n,n) : Nat}
  E.cutoff(n,lo)

def power_width(+e: U32, lo: N.le(1023n,U32.to_nat(e)), hi: N.lt(U32.to_nat(e),1075n)) ->
    {L.pow2(Nat.sub(52n,distance(e))) == L.pow2(Nat.sub(1075n,U32.to_nat(e))) : Nat}:
  Equal.cong(Nat,Nat,L.pow2,Nat.sub(52n,distance(e)),Nat.sub(1075n,U32.to_nat(e)),shift_width(e,lo,hi))

def rank_at(+r: Nat, +p: Nat, +q: Nat, +w: Nat, +f: Nat, eq: {q == p : Nat}, h: {r == Nat.add(Nat.mul(q,w),f) : Nat}) ->
    {r == Nat.add(Nat.mul(p,w),f) : Nat}:
  %eq : {r == Nat.add(Nat.mul(_,w),f) : Nat}
  h

def rank_fields(+a: U32, +b: U32) ->
    {R.rank(F.F64{a,b}) == Nat.add(Nat.mul(Nat.add(L.scale(D.neg(a),L.pow2(11n)),M.exponent(a)),L.pow2(Nat.add(20n,32n))),
      Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),L.pow2(32n)),U32.to_nat(b))) : Nat}:
  +p = Nat.add(L.scale(D.neg(a),L.pow2(11n)),M.exponent(a))
  rank_at(R.rank(F.F64{a,b}),p,U32.to_nat(U32.shrn(a,20n)),L.pow2(Nat.add(20n,32n)),
    Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),L.pow2(32n)),U32.to_nat(b)),H.rank(a),V.fields(a,b))
