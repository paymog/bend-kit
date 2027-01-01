import Base
import ./magnitude-proof.bend as M
import ./mul-split-proof.bend as Split
import ./order-proof.bend as O
import ./div-window-proof.bend as W
import ./sub-model-proof.bend as Sub
import bend-mathlib@0.8.0.0/nat.bend as N
def product.pos(r: Nat,+p: Nat,hr: N.lt(0n,r),hp: N.lt(0n,p)) -> N.lt(0n,Nat.mul(r,p)):
  match r:
    case 0n: hr
    case 1n+ +j: N.lt_of_lt_of_le(0n,p,Nat.add(p,Nat.mul(j,p)),hp,N.le_add_right(p,Nat.mul(j,p)))

def positive(+r: Nat,k: Nat,+h: N.lt(0n,r)) -> N.lt(0n,Split.place(r,k)):
  match k:
    case 0n: {==}
    case 1n+ +j: product.pos(r,Split.place(r,j),h,positive(r,j,h))

def take.bound(+base: U32,+r: Nat,+k: Nat,+xs: M.Limbs,+er: {U32.to_nat(base) == r : Nat},
  +pos: N.lt(0n,r),digits: M.digits(base,xs)) -> N.lt(M.value(r,List.take(&2,U32,xs,k)),Split.place(r,k)):
  match k xs:
    case 0n Nil{}: {==}
    case 0n x <> t: {==}
    case 1n+j Nil{}: positive(r,1n+j,pos)
    case 1n+ +j +x <> +t:
      (hd,td) = digits
      +p = Split.place(r,j)
      +v = M.value(r,List.take(&2,U32,t,j))
      +a = U32.to_nat(x)
      +lim = Nat.mul(r,p)
      %Equal.sym(Nat,Nat.add(0n,lim),lim,N.zero_add(lim)) : N.lt(Nat.add(a,Nat.mul(r,v)),_)
      O.lift_lt(r,a,0n,v,p,O.digit(base,r,x,er,hd),take.bound(base,r,j,t,er,pos,td))

def bracket(+p: Nat,+n: Nat,+h: Nat,+l: Nat,+e: {n == Nat.add(l,Nat.mul(p,h)) : Nat},lt: N.lt(l,p)) -> W.Quotient<p,n,h>:
  +ph = Nat.mul(p,h)
  +hp = Nat.mul(h,p)
  +sum = Nat.add(l,ph)
  +hi = Nat.mul(1n+h,p)
  +row = N.add_lt_add_right(l,p,ph,lt)
  +lim = Equal.cong(Nat,Nat,w => Nat.add(p,w),hp,ph,N.mul_comm(h,p))
  +lower : N.le(hp,n) = (%N.mul_comm(p,h) : N.le(_,n);
    Sub.le.right(ph,sum,n,Equal.sym(Nat,n,sum,e),N.le_add_left(ph,l)))
  +upper : N.lt(n,hi) = (%Equal.sym(Nat,n,sum,e) : N.lt(_,hi); %Equal.sym(Nat,hi,Nat.add(p,ph),lim) : N.lt(sum,_); row)
  W.Quotient{lower,upper}

def prefix(+base: U32,+r: Nat,+k: Nat,+xs: M.Limbs,er: {U32.to_nat(base) == r : Nat},
  pos: N.lt(0n,r),digits: M.digits(base,xs)) -> W.Quotient<Split.place(r,k),M.value(r,xs),M.value(r,List.drop(&2,U32,xs,k))>:
  bracket(Split.place(r,k),M.value(r,xs),M.value(r,List.drop(&2,U32,xs,k)),M.value(r,List.take(&2,U32,xs,k)),
    Split.split(r,k,xs),take.bound(base,r,k,xs,er,pos,digits))
