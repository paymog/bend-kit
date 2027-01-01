import Base
import bend-mathlib@0.8.0.0/nat.bend as N

def coefficient(+k: Nat,+block: Nat,+d: Nat,+w: Nat,+n: Nat,
    lower: N.le(Nat.mul(Nat.mul(k,block),d),n),upper: N.lt(n,Nat.mul(Nat.mul(2n+w,block),d))) -> N.lt(k,2n+w):
  N.lt_of_mul_lt_mul_right(k,2n+w,block,
    N.lt_of_mul_lt_mul_right(Nat.mul(k,block),Nat.mul(2n+w,block),d,
      N.lt_of_le_of_lt(Nat.mul(Nat.mul(k,block),d),n,Nat.mul(Nat.mul(2n+w,block),d),lower,upper)))

def room(+factor: Nat,+k: Nat,+w: Nat,safe: N.le(1n+Nat.mul(2n,factor),k),large: N.lt(k,2n+w)) -> N.le(Nat.mul(2n,factor),w):
  +f = Nat.mul(2n,factor)
  N.succ_le_of_lt(1n+f,2n+w,N.lt_of_le_of_lt(1n+f,k,2n+w,safe,large))

def lower(+k: Nat,+block: Nat,+power: Nat,+d: Nat,+num: Nat,+coef: Nat,
    leading: N.le(Nat.mul(k,block),power),table: N.le(Nat.mul(power,d),num),nonzero: N.le(1n,coef)) ->
    N.le(Nat.mul(Nat.mul(k,block),d),Nat.mul(coef,num)):
  +a = Nat.mul(Nat.mul(k,block),d)
  +b = Nat.mul(power,d)
  N.le_trans(a,b,Nat.mul(coef,num),N.mul_le_mul_right(Nat.mul(k,block),power,d,leading),
    N.le_trans(b,num,Nat.mul(coef,num),table,(%N.one_mul(num) : N.le(_,Nat.mul(coef,num)); N.mul_le_mul_right(1n,coef,num,nonzero))))
