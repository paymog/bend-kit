import Base
import ./decimal-positive-cut-proof.bend as Pow
import ./decimal-retained-proof.bend as Order
import ./trunc-proof.bend as Trunc
import bend-mathlib@0.8.0.0/nat.bend as N

def add_pow(x: Nat,+y: Nat,+a: Nat) -> {Nat.pow(a,Nat.add(x,y)) == Nat.mul(Nat.pow(a,x),Nat.pow(a,y)) : Nat}:
  match x:
    case 0n: Equal.sym(Nat,Nat.mul(1n,Nat.pow(a,y)),Nat.pow(a,y),N.one_mul(Nat.pow(a,y)))
    case 1n+ +p:
      +u = Nat.pow(a,p)
      +v = Nat.pow(a,y)
      %Equal.sym(Nat,Nat.pow(a,Nat.add(p,y)),Nat.mul(u,v),add_pow(p,y,a)) : {Nat.mul(a,_) == Nat.mul(Nat.mul(a,u),v) : Nat}
      Equal.sym(Nat,Nat.mul(Nat.mul(a,u),v),Nat.mul(a,Nat.mul(u,v)),N.mul_assoc(a,u,v))

def pow_pow(x: Nat,+y: Nat,+a: Nat) -> {Nat.pow(Nat.pow(a,y),x) == Nat.pow(a,Nat.mul(x,y)) : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +p:
      +j = Nat.mul(p,y)
      +base = Nat.pow(a,y)
      %Equal.sym(Nat,Nat.pow(base,p),Nat.pow(a,j),pow_pow(p,y,a)) : {Nat.mul(base,_) == Nat.pow(a,Nat.mul(1n+p,y)) : Nat}
      Equal.sym(Nat,Nat.pow(a,Nat.add(y,j)),Nat.mul(base,Nat.pow(a,j)),add_pow(y,j,a))

def base_le(k: Nat,+a: Nat,+b: Nat,+le: N.le(a,b)) -> N.le(Nat.pow(a,k),Nat.pow(b,k)):
  match k:
    case 0n: {==}
    case 1n+ +j:
      +p = Nat.pow(a,j)
      +q = Nat.pow(b,j)
      N.le_trans(Nat.mul(a,p),Nat.mul(a,q),Nat.mul(b,q),N.mul_le_mul_left(p,q,a,base_le(j,a,b,le)),N.mul_le_mul_right(a,b,q,le))

def base_lt(+j: Nat,+a: Nat,+b: Nat,+lt: N.lt(a,b)) -> N.lt(Nat.pow(a,1n+j),Nat.pow(b,1n+j)):
  +p = Nat.pow(a,j)
  +q = Nat.pow(b,j)
  +below = N.mul_le_mul_left(p,q,a,base_le(j,a,b,N.le_of_lt(a,b,lt)))
  +pos = N.lt_of_le_of_lt(0n,a,b,N.zero_le(a),lt)
  N.lt_of_le_of_lt(Nat.mul(a,p),Nat.mul(a,q),Nat.mul(b,q),below,Order.scale_strict(a,b,q,Pow.power_pos(j,b,pos),lt))

def cancel_case(swap: Bool,+j: Nat,+a: Nat,+b: Nat,test: {Cmp.is_lt(Nat.cmp(b,a)) == swap : Bool},
    le: N.le(Nat.pow(a,1n+j),Nat.pow(b,1n+j))) -> N.le(a,b):
  match swap:
    case False{}: N.le_of_not_lt(b,a,test)
    case True{}:
      +p = Nat.pow(a,1n+j)
      +q = Nat.pow(b,1n+j)
      Empty.absurd(N.le(a,b),Trunc.false_true(Equal.trans(Bool,False{},Cmp.is_lt(Nat.cmp(q,p)),True{},
        Equal.sym(Bool,Cmp.is_lt(Nat.cmp(q,p)),False{},N.not_lt_of_le(p,q,le)),base_lt(j,b,a,test))))

def cancel(+j: Nat,+a: Nat,+b: Nat,le: N.le(Nat.pow(a,1n+j),Nat.pow(b,1n+j))) -> N.le(a,b):
  cancel_case(Cmp.is_lt(Nat.cmp(b,a)),j,a,b,{==},le)

def cross(+v: Nat,+u: Nat,+a: Nat,+b: Nat,+i: Nat,+j: Nat,b_pos: N.lt(0n,b),
    base: N.le(Nat.pow(a,1n+v),Nat.pow(b,u)),exp: N.le(Nat.mul(i,u),Nat.mul(1n+v,j))) -> N.le(Nat.pow(a,i),Nat.pow(b,j)):
  +w : Nat = 1n+v
  +x = Nat.pow(a,i)
  +y = Nat.pow(b,j)
  +middle = Nat.pow(Nat.pow(b,u),i)
  +lo = Nat.pow(b,Nat.mul(i,u))
  +hi = Nat.pow(b,Nat.mul(w,j))
  +l1 : N.le(Nat.pow(x,w),middle) =
    (%Equal.sym(Nat,Nat.pow(x,w),Nat.pow(a,Nat.mul(w,i)),pow_pow(w,i,a)) : N.le(_,middle);
     %N.mul_comm(i,w) : N.le(Nat.pow(a,_),middle);
     %pow_pow(i,w,a) : N.le(_,middle); base_le(i,Nat.pow(a,w),Nat.pow(b,u),base))
  +l2 : N.le(middle,hi) = (%Equal.sym(Nat,middle,lo,pow_pow(i,u,b)) : N.le(_,hi); Pow.power_mono(Nat.mul(i,u),Nat.mul(w,j),b,b_pos,exp))
  +l3 : N.le(Nat.pow(x,w),Nat.pow(y,w)) = (%Equal.sym(Nat,Nat.pow(y,w),hi,pow_pow(w,j,b)) : N.le(Nat.pow(x,w),_);
    N.le_trans(Nat.pow(x,w),middle,hi,l1,l2))
  cancel(v,x,y,l3)
