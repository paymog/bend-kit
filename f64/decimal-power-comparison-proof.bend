import Base
import ./decimal-limb-proof.bend as Big
import ./decimal-log-bound-proof.bend as Log
import ./decimal-width-limit-proof.bend as Limit
import ./decimal-fix-proof.bend as Fix
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def binary(+n: Nat) -> {Nat.pow(2n,n) == L.pow2(n) : Nat}:
  +p = Nat.mul(n,1n)
  Equal.trans(Nat,Nat.pow(2n,n),L.pow2(p),L.pow2(n),Big.block_power(n,1n),Equal.cong(Nat,Nat,L.pow2,p,n,N.mul_one(n)))

def from_binary(+v: Nat,+u: Nat,+i: Nat,+j: Nat,base: N.le(L.pow2(1n+v),Nat.pow(10n,u)),
    order: N.le(Nat.mul(i,u),Nat.mul(1n+v,j))) -> N.le(L.pow2(i),Nat.pow(10n,j)):
  +w : Nat = 1n+v
  +bin : N.le(Nat.pow(2n,w),Nat.pow(10n,u)) = (%Equal.sym(Nat,Nat.pow(2n,w),L.pow2(w),binary(w)) : N.le(_,Nat.pow(10n,u)); base)
  %binary(i) : N.le(_,Nat.pow(10n,j))
  Log.cross(v,u,2n,10n,i,j,{==},bin,order)

def to_binary(+v: Nat,+u: Nat,+i: Nat,+j: Nat,base: N.le(Nat.pow(10n,1n+v),L.pow2(u)),
    order: N.le(Nat.mul(i,u),Nat.mul(1n+v,j))) -> N.le(Nat.pow(10n,i),L.pow2(j)):
  +w : Nat = 1n+v
  +dec : N.le(Nat.pow(10n,w),Nat.pow(2n,u)) = (%Equal.sym(Nat,Nat.pow(2n,u),L.pow2(u),binary(u)) : N.le(Nat.pow(10n,w),_); base)
  %binary(j) : N.le(Nat.pow(10n,i),_)
  Log.cross(v,u,10n,2n,i,j,{==},dec,order)

def narrow() -> N.le(Nat.pow(10n,3n),L.pow2(10n)):
  {==}

def lo(+i: Nat,+j: Nat,order: N.le(Nat.mul(i,10n),Nat.mul(3n,j))) -> N.le(Nat.pow(10n,i),L.pow2(j)):
  to_binary(2n,10n,i,j,narrow(),order)

def hi(+i: Nat,+j: Nat,+base: Nat,+cap: Nat,radix: Fix.Radix<base,cap>,order: N.le(Nat.mul(i,16n),Nat.mul(53n,j))) -> N.le(L.pow2(i),Nat.pow(10n,j)):
  +a = L.pow2(53n)
  +b = Nat.pow(10n,16n)
  from_binary(52n,16n,i,j,N.le_of_lt(a,b,Limit.limit(base,cap,radix)),order)
