import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-split-proof.bend as S
import ./div-prefix-proof.bend as Prefix
import ./div-window-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def drop.zero(xs: M.Limbs) -> {xs == List.drop(&2,U32,xs,0n) : M.Limbs}:
  match xs:
    case Nil{}: {==}
    case x <> t: {==}

def head.next(+r: Nat,+k: Nat,+xs: M.Limbs) ->
  {M.value(r,List.drop(&2,U32,xs,k)) == Nat.add(U32.to_nat(B.Mag.at(xs,k)),Nat.mul(r,M.value(r,List.drop(&2,U32,xs,1n+k)))) : Nat}:
  match k xs:
    case 0n Nil{}: Equal.sym(Nat,Nat.mul(r,0n),0n,N.mul_zero(r))
    case 0n +x <> +t:
      Equal.cong(M.Limbs,Nat,v => Nat.add(U32.to_nat(x),Nat.mul(r,M.value(r,v))),t,List.drop(&2,U32,t,0n),drop.zero(t))
    case 1n+j Nil{}: Equal.sym(Nat,Nat.mul(r,0n),0n,N.mul_zero(r))
    case 1n+j x <> t: head.next(r,j,t)

def low(+p: Nat,+x: Nat,+q: Nat,w: W.Quotient<p,x,q>) -> N.le(Nat.mul(q,p),x):
  W.Quotient{lo,_} = w
  lo

def drop.bound(+base: U32,+r: Nat,+k: Nat,+xs: M.Limbs,er: {U32.to_nat(base) == r : Nat},pos: N.lt(0n,r),d: M.digits(base,xs),
  h: N.lt(M.value(r,xs),Nat.mul(r,S.place(r,k)))) -> N.lt(M.value(r,List.drop(&2,U32,xs,k)),r):
  +p = S.place(r,k)
  +w = M.value(r,List.drop(&2,U32,xs,k))
  N.lt_of_mul_lt_mul_right(w,r,p,N.lt_of_le_of_lt(Nat.mul(w,p),M.value(r,xs),Nat.mul(r,p),
    low(p,M.value(r,xs),w,Prefix.prefix(base,r,k,xs,er,pos,d)),h))

def tail.zero(+r: Nat,+a: Nat,n: Nat,h: N.lt(Nat.add(a,Nat.mul(r,n)),r)) -> {n == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +p = Nat.mul(r,1n+j)
      +sum = Nat.add(a,p)
      +lo : N.le(r,p) = (%N.mul_comm(1n+j,r) : N.le(r,_); N.le_add_right(r,Nat.mul(j,r)))
      Empty.absurd({1n+j == 0n : Nat},N.lt_irrefl(r)(N.lt_of_le_of_lt(r,sum,r,N.le_trans(r,p,sum,lo,N.le_add_left(p,a)),h)))

def one(+r: Nat,+v: Nat,+a: Nat,+n: Nat,+e: {v == Nat.add(a,Nat.mul(r,n)) : Nat},h: N.lt(v,r)) -> {v == a : Nat}:
  +p = Nat.mul(r,n)
  +sum = Nat.add(a,p)
  +small : N.lt(sum,r) = (%e : N.lt(_,r); h)
  +z = tail.zero(r,a,n,small)
  Equal.trans(Nat,v,sum,a,e,
    Equal.trans(Nat,sum,Nat.add(a,Nat.mul(r,0n)),a,Equal.cong(Nat,Nat,w => Nat.add(a,Nat.mul(r,w)),n,0n,z),
      (%Equal.sym(Nat,Nat.mul(r,0n),0n,N.mul_zero(r)) : {Nat.add(a,_) == a : Nat}; N.add_zero(a))))

def two(+r: Nat,+k: Nat,+xs: M.Limbs,h: N.lt(M.value(r,List.drop(&2,U32,xs,1n+k)),r)) ->
  {M.value(r,List.drop(&2,U32,xs,k)) == Nat.add(U32.to_nat(B.Mag.at(xs,k)),Nat.mul(r,U32.to_nat(B.Mag.at(xs,1n+k)))) : Nat}:
  +a = U32.to_nat(B.Mag.at(xs,k))
  +b = U32.to_nat(B.Mag.at(xs,1n+k))
  +v = M.value(r,List.drop(&2,U32,xs,k))
  +p = M.value(r,List.drop(&2,U32,xs,1n+k))
  +q = M.value(r,List.drop(&2,U32,xs,2n+k))
  Equal.trans(Nat,v,Nat.add(a,Nat.mul(r,p)),Nat.add(a,Nat.mul(r,b)),head.next(r,k,xs),
    Equal.cong(Nat,Nat,n => Nat.add(a,Nat.mul(r,n)),p,b,one(r,p,b,q,head.next(r,1n+k,xs),h)))
