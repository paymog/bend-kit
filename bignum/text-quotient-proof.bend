import Base
import ./div-window-proof.bend as W
import ./div-prefix-proof.bend as Prefix
import ./div-normal-factor-proof.bend as Norm
import ./add-limbs-proof.bend as A
import ./div-scale-proof.bend as Scale
import bend-mathlib@0.8.0.0/nat.bend as N

def exactly(+b: Nat,+x: Nat,+q: Nat,pos: N.lt(0n,b),mine: W.Quotient<b,x,q>) -> {Nat.div(x,b) == q : Nat}:
  W.Quotient{lo,hi} = mine
  +d = Nat.div(x,b)
  W.exact(b,x,q,d,hi,N.div_mul_le_self(x,b),W.next.lower(b,x,q,d,lo,Norm.upper(b,x,d,W.from.div(b,x,pos))))

def nested(+b: Nat,+c: Nat,+x: Nat,+u: Nat,+v: Nat,w0: W.Quotient<b,x,u>,w1: W.Quotient<c,u,v>) -> W.Quotient<Nat.mul(c,b),x,v>:
  W.Quotient{lo0,hi0} = w0
  W.Quotient{lo1,hi1} = w1
  +p = Nat.mul(c,b)
  +q = Nat.mul(v,c)
  +low = Nat.mul(q,b)
  +bot = Nat.mul(v,p)
  +pre = Nat.mul(1n+u,b)
  +hi = Nat.mul(1n+v,c)
  +mid = Nat.mul(hi,b)
  +end = Nat.mul(1n+v,p)
  +h = N.le_trans(low,Nat.mul(u,b),x,N.mul_le_mul_right(q,u,b,lo1),lo0)
  +lt = N.lt_of_lt_of_le(x,pre,mid,hi0,N.mul_le_mul_right(1n+u,hi,b,N.succ_le_of_lt(u,hi,hi1)))
  W.Quotient{A.le.rewrite(low,bot,x,N.mul_assoc(v,c,b),h),Scale.lt.right(x,mid,end,N.mul_assoc(1n+v,c,b),lt)}

def div.div(+b: Nat,+c: Nat,+x: Nat,+pb: N.lt(0n,b),+pc: N.lt(0n,c)) -> {Nat.div(x,Nat.mul(c,b)) == Nat.div(Nat.div(x,b),c) : Nat}:
  +u = Nat.div(x,b)
  +v = Nat.div(u,c)
  exactly(Nat.mul(c,b),x,v,Prefix.product.pos(c,b,pc,pb),nested(b,c,x,u,v,W.from.div(b,x,pb),W.from.div(c,u,pc)))
