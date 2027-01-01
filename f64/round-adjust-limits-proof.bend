import Base
import ./f64.bend as F
import ./round-rank-proof.bend as R
import ./round-grid-proof.bend as G
import ./round-adjust-interval-proof.bend as I
import ./round-remainder-proof.bend as J
import ./round-significand-proof.bend as S
import ./round-packed-value-proof.bend as V
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fraction_lt(+a: U32, +b: U32, +m: Nat, +h: Nat, +w: Nat,
    ah: N.lt(U32.to_nat(S.fraction(a)),h), bh: N.lt(U32.to_nat(b),m), ew: {w == Nat.mul(h,m) : Nat}) ->
    N.lt(Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),m),U32.to_nat(b)),w):
  %Equal.sym(Nat,w,Nat.mul(h,m),ew) : N.lt(Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),m),U32.to_nat(b)),_)
  J.rem_lt(m,U32.to_nat(S.fraction(a)),U32.to_nat(b),h,ah,bh)

def fraction_binary(+a: U32, +b: U32) ->
    N.lt(Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),L.pow2(32n)),U32.to_nat(b)),L.pow2(Nat.add(20n,32n))):
  fraction_lt(a,b,L.pow2(32n),L.pow2(20n),L.pow2(Nat.add(20n,32n)),S.fraction_room(a),L.u32_to_nat_lt(b),V.combined_power())

def target_limit(+k: Nat, +n: Nat, +x: F.F64, +p: Nat, +f: Nat, h: N.le(k,n),
    rank: {R.rank(x) == Nat.add(Nat.mul(p,L.pow2(n)),f) : Nat}, room: N.lt(f,L.pow2(n))) ->
    N.le(R.target(k,x),Nat.mul(1n+p,L.pow2(n))):
  G.bucket_bound(k,n,1n+p,x,h,I.below_next(p,L.pow2(n),f,R.rank(x),rank,room))

def sig_limits(+p: Nat, +w: Nat, +f: Nat, +r: Nat, +u: Nat, +v: Nat, +target: Nat,
    cut: {r == Nat.add(Nat.mul(p,w),f) : Nat}, step: {target == Nat.add(r,u) : Nat},
    +total: {v == Nat.add(Nat.add(w,f),u) : Nat}, h: N.le(target,Nat.mul(1n+p,w))) ->
    N.le(w,v) & N.le(v,Nat.add(w,w)):
  +upper : N.le(Nat.add(r,u),Nat.mul(1n+p,w)) = (%step : N.le(_,Nat.mul(1n+p,w)); h)
  (I.sig_lower(w,f,u,v,total),I.upper_at(w,f,p,r,u,v,total,cut,upper))
