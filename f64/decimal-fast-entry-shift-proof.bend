import Base
import ./f64.bend as F
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-fast-shift-bound-proof.bend as Bound
import ./decimal-fast-growth-proof.bend as Growth
import ./decimal-fast-shift-word-proof.bend as Shift
import ./decimal-fast-div10-proof.bend as Div
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fix-proof.bend as Fix
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def normalized_to_bounds(+base: Nat,+cap: Nat,+x: U32,+i: U32,+e: Nat,+k: Nat,+D: Nat,+A: Nat,+H: Nat,+K: Nat,+radix: Fix.Radix<base,cap>,
    +K_eq: {L.pow2(k) == K : Nat},A_rank: {Nat.pow(10n,698n) == A : Nat},h_rank: {Nat.mul(H,D) == A : Nat},
    D_pos: N.lt(0n,D),fit: N.le(U32.to_nat(x),2099n),index: {Nat.add(U32.to_nat(i),U32.to_nat(Word.estimate(78913,x))) == 768n : Nat},
    pair: N.le(Nat.mul(L.pow2(Nat.add(e,127n)),D),Nat.mul(Nat.pow(10n,U32.to_nat(i)),K)) &
      N.lt(Nat.mul(Nat.pow(10n,U32.to_nat(i)),K),Nat.mul(L.pow2(Nat.add(e,128n)),D)),
    binary: N.le(L.pow2(1156n),H) & N.le(H,L.pow2(1157n)),
    a: {Nat.add(k,1156n) == Nat.add(3051n,153n) : Nat},b: {Nat.add(Nat.add(k,4n),1157n) == Nat.add(3058n,151n) : Nat}) -> Bound.Bounds<U32.to_nat(x),e>:
  (lo,hi) = pair
  +j = U32.to_nat(i)
  +v = U32.to_nat(x)
  +q = Nat.pow(10n,j)
  +r = L.pow2(k)
  +u = Nat.mul(q,K)
  +w = Nat.mul(r,q)
  +l = Nat.mul(L.pow2(Nat.add(e,127n)),D)
  +h = Nat.mul(L.pow2(Nat.add(e,128n)),D)
  +move = Equal.trans(Nat,u,Nat.mul(q,r),w,Equal.cong(Nat,Nat,n => Nat.mul(q,n),K,r,Equal.sym(Nat,r,K,K_eq)),N.mul_comm(q,r))
  Bound.bounds_at(v,e,k,1156n,1157n,D,A,H,D_pos,h_rank,binary,
    Bound.cache_scale(v,e,j,k,D,A,Growth.native(base,cap,x,i,A,radix,A_rank,fit,index),Cell.le_right_at(l,u,w,move,lo),
      Div.lt_at(w,u,h,Equal.sym(Nat,u,w,move),hi)),a,b)

def from_bounds(+be: U32,+e: U32,+x: Nat,+b: Nat,equation: {x == Nat.add(U32.to_nat(be),b) : Nat},
    fit: Bound.Bounds<x,U32.to_nat(e)>) -> Shift.Shift<U32.to_nat(be),U32.to_nat(e),b,U32.to_nat(Shift.amount(be,e))>:
  Bound.Bounds{lo,hi} = fit
  +be0 = U32.to_nat(be)
  +e0 = U32.to_nat(e)
  +lhs = Nat.add(e0,x)
  +mnt = Nat.add(e0,Nat.add(be0,b))
  +mid = Nat.add(Nat.add(e0,be0),b)
  +out = Nat.add(Nat.add(be0,e0),b)
  +rank = Equal.trans(Nat,lhs,mnt,out,Equal.cong(Nat,Nat,j => Nat.add(e0,j),x,Nat.add(be0,b),equation),
    Equal.trans(Nat,mnt,mid,out,Equal.sym(Nat,mid,mnt,N.add_assoc(e0,be0,b)),
      Equal.cong(Nat,Nat,j => Nat.add(j,b),Nat.add(e0,be0),Nat.add(be0,e0),N.add_comm(e0,be0))))
  Shift.exact(be,e,b,Cell.le_right_at(3052n,lhs,out,rank,lo),Cell.le_left_at(out,lhs,3058n,Equal.sym(Nat,lhs,out,rank),hi))
