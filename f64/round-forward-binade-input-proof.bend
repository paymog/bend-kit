import Base
import ./f64.bend as F
import ./round-forward-source-band-proof.bend as Source
import ./decimal-reader-right-route-proof.bend as Word
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-printer-fields-proof.bend as Fields
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N


def center(+e: U32,+n: Nat,+d: Nat,+hidden: Nat,+coarse: Nat,+be: U32,+h: U32,
    rank: {U32.to_nat(e) == Nat.add(U32.to_nat(4096),U32.to_nat(be)) : Nat},bias: {Nat.add(U32.to_nat(4096),U32.to_nat(1)) == U32.to_nat(4097) : Nat},
    edge: {Nat.mul(hidden,L.pow2(coarse)) == L.pow2(116n) : Nat},left: Source.Lower<e,n,d>,
    exp: {Fields.exponent(h) == be : U32},test: {U32.is_gt(Fields.exponent(h),1) == True{} : Bool}) ->
    N.le(Cell.center(hidden,Nat.mul(L.pow2(coarse),d)),Nat.double(n)):
  +u = U32.to_nat(4096)
  +v = U32.to_nat(1)
  +b = U32.to_nat(be)
  +f = U32.to_nat(4097)
  +x = U32.to_nat(e)
  +gt = Equal.trans(Bool,U32.is_gt(be,1),U32.is_gt(Fields.exponent(h),1),True{},
    Equal.cong(U32,Bool,j => U32.is_gt(j,1),be,Fields.exponent(h),Equal.sym(U32,Fields.exponent(h),be,exp)),test)
  +big = N.add_lt_add_left(v,b,u,Word.greater(be,1,gt))
  +above : N.lt(f,x) = (%bias : N.lt(_,x); %Equal.sym(Nat,x,Nat.add(u,b),rank) : N.lt(Nat.add(u,v),_); big)
  Source.lower_center(hidden,n,d,L.pow2(coarse),L.pow2(116n),edge,Source.nonfloor(e,n,d,above,left))
