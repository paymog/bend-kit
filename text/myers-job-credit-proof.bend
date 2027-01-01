import Base
import ./myers-fuel-proof.bend as F
import ../collections/vec-list-model.bend as V
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def credit(+mass: Nat) -> Nat: Nat.sub(Nat.mul(8n,mass),3n)

def funded(+mass: Nat,h: N.lt(0n,mass)) -> N.le(8n,Nat.mul(8n,mass)):
  N.mul_le_mul_left(1n,mass,8n,N.succ_le_of_lt(0n,mass,h))

def paid(+mass: Nat,h: N.lt(0n,mass)) -> {3n+credit(mass) == Nat.mul(8n,mass) : Nat}:
  +n = Nat.mul(8n,mass)
  P.add_sub(3n,n,N.le_trans(3n,8n,n,{==},funded(mass,h)))

def leaf(+mass: Nat,+h: N.lt(0n,mass)) -> N.le(4n,credit(mass)):
  +n = Nat.mul(8n,mass)
  V.cancel_le(3n,4n,credit(mass),(%Equal.sym(Nat,3n+credit(mass),n,paid(mass,h)) : N.le(7n,_); N.le_trans(7n,8n,n,{==},funded(mass,h))))

def fork(+mass: Nat,+l: Nat,+r: Nat,positive: N.lt(0n,mass),lp: N.lt(0n,l),rp: N.lt(0n,r),add: N.le(Nat.add(l,r),mass)) ->
  N.le(3n+Nat.add(credit(l),credit(r)),credit(mass)):
  +a = credit(l)
  +b = credit(r)
  +z = Nat.mul(8n,mass)
  V.cancel_le(3n,3n+Nat.add(a,b),credit(mass),(
    %Equal.sym(Nat,3n+credit(mass),z,paid(mass,positive)) : N.le(6n+Nat.add(a,b),_);
    %F.margins(a,b) : N.le(_,z);
    %Equal.sym(Nat,3n+a,Nat.mul(8n,l),paid(l,lp)) : N.le(Nat.add(_,3n+b),z);
    %Equal.sym(Nat,3n+b,Nat.mul(8n,r),paid(r,rp)) : N.le(Nat.add(Nat.mul(8n,l),_),z);
    %N.mul_add(8n,l,r) : N.le(_,z);
    N.mul_le_mul_left(Nat.add(l,r),mass,8n,add)))

def within(+mass: Nat) -> N.le(credit(mass),Nat.add(Nat.mul(8n,mass),8n)):
  +n = Nat.mul(8n,mass)
  N.le_trans(credit(mass),n,Nat.add(n,8n),N.sub_le(n,3n),N.le_add_right(n,8n))
