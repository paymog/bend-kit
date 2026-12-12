import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-direction-proof.bend as D
import ./round-rank-proof.bend as R
import ./round-pack-prefix-proof.bend as P
import ./round-exponent-proof.bend as E
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Witness(+s: Bool, +e: Nat, +r: Nat, +y: F.F64) -> Type:
  {R.rank(y) == r : Nat} & {D.neg(F.F64.hi(y)) == s : Bool} &
  N.le(e,M.exponent(F.F64.hi(y))) & N.lt(M.exponent(F.F64.hi(y)),1076n)

def from_fields(+s: Bool, +e: Nat, +r: Nat, +exp: Nat, +y: F.F64, rank: {R.rank(y) == r : Nat},
    lo: N.le(e,exp), hi: N.lt(exp,1076n), fields: {D.neg(F.F64.hi(y)) == s : Bool} & {M.exponent(F.F64.hi(y)) == exp : Nat}) -> Witness(s,e,r,y):
  (sign,+ef) = fields
  +ey = M.exponent(F.F64.hi(y))
  (rank,(sign,((%Equal.sym(Nat,ey,exp,ef) : N.le(e,_); lo),L.lt_rw(ey,exp,1076n,ef,hi))))

def transport(+s: Bool, +e: Nat, +r: Nat, +y: F.F64, +z: F.F64, eq: {y == z : F.F64}, witness: Witness(s,e,r,z)) -> Witness(s,e,r,y):
  %Equal.sym(F.F64,y,z,eq) : Witness(s,e,r,_)
  witness

def packed(+s: Bool, +e: Nat, +r: Nat, +p: U32, +a: U32, +b: U32,
    lo: N.le(e,U32.to_nat(p)), +hi: N.lt(U32.to_nat(p),1076n),
    rank: {R.rank(F.F64.pack(F.u01(s),p,a,b)) == r : Nat}) -> Witness(s,e,r,F.F64.pack(F.u01(s),p,a,b)):
  from_fields(s,e,r,U32.to_nat(p),F.F64.pack(F.u01(s),p,a,b),rank,lo,hi,P.fields(s,p,a,b,E.exp_room(U32.to_nat(p),hi)))
