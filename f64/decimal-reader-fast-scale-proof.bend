import Base
import ./decimal-cache-narrow-proof.bend as Order
import bend-mathlib@0.8.0.0/nat.bend as N

def substitute(+rank: Nat,+f: Nat,+s: Nat,+u: Nat,+k: Nat,+eq: {Nat.mul(f,s) == Nat.mul(u,k) : Nat}) ->
    {Nat.mul(Nat.mul(rank,f),s) == Nat.mul(Nat.mul(rank,u),k) : Nat}:
  +p = Nat.mul(rank,Nat.mul(f,s))
  +q = Nat.mul(rank,Nat.mul(u,k))
  +z = Nat.mul(Nat.mul(rank,u),k)
  Equal.trans(Nat,Nat.mul(Nat.mul(rank,f),s),p,z,N.mul_assoc(rank,f,s),
    Equal.trans(Nat,p,q,z,Equal.cong(Nat,Nat,v => Nat.mul(rank,v),Nat.mul(f,s),Nat.mul(u,k),eq),
      Equal.sym(Nat,z,q,N.mul_assoc(rank,u,k))))

def transported(+lo: Nat,+hi: Nat,+base: Nat,+coef: Nat,+num: Nat,+den: Nat,+scale: Nat,+point: Nat,+unit: Nat,+factor: Nat,
    +factor_pos: N.lt(0n,factor),
    +value: {Nat.mul(Nat.mul(coef,num),scale) == Nat.mul(point,factor) : Nat},
    +step: {Nat.mul(Nat.mul(base,den),scale) == Nat.mul(unit,factor) : Nat},
    enclosure: N.le(Nat.mul(lo,Nat.mul(base,den)),Nat.mul(coef,num)) & N.le(Nat.mul(coef,num),Nat.mul(hi,Nat.mul(base,den)))) ->
    N.le(Nat.mul(lo,unit),point) & N.le(point,Nat.mul(hi,unit)):
  (a,b) = enclosure
  +f = Nat.mul(base,den)
  +z = Nat.mul(coef,num)
  (Order.cancel_le(Nat.mul(lo,unit),point,factor,factor_pos,
    (%substitute(lo,f,scale,unit,factor,step) : N.le(_,Nat.mul(point,factor)); %value : N.le(Nat.mul(Nat.mul(lo,f),scale),_);
      N.mul_le_mul_right(Nat.mul(lo,f),z,scale,a))),
   Order.cancel_le(point,Nat.mul(hi,unit),factor,factor_pos,
    (%value : N.le(_,Nat.mul(Nat.mul(hi,unit),factor)); %substitute(hi,f,scale,unit,factor,step) : N.le(Nat.mul(z,scale),_);
      N.mul_le_mul_right(z,Nat.mul(hi,f),scale,b))))

