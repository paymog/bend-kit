import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-split-proof.bend as S
import ./div-prefix-proof.bend as P
import ./div-top-proof.bend as Top
import ./sub-model-proof.bend as Sub
import bend-mathlib@0.8.0.0/nat.bend as N

def top.valid(+base: U32,+xs: M.Limbs,+zero: N.lt(0n,U32.to_nat(base)),d: M.digits(base,xs)) -> N.lt(U32.to_nat(B.Mag.top(xs)),U32.to_nat(base)):
  match xs:
    case Nil{}: zero
    case x <> Nil{}:
      (hd,_) = d
      hd
    case x <> y <> t:
      (_,td) = d
      top.valid(base,y <> t,zero,td)

def nonempty.top(+t: M.Limbs,+x: U32,h: M.top.ok(x <> t)) -> N.lt(0n,U32.to_nat(B.Mag.top(x <> t))):
  match t:
    case Nil{}: h
    case y <> ys: nonempty.top(ys,y,h)

def top.nonzero(+xs: M.Limbs,+k: Nat,e: {B.Mag.len(xs) == 1n+k : Nat},h: M.top.ok(xs)) -> N.lt(0n,U32.to_nat(B.Mag.top(xs))):
  match xs:
    case Nil{}: Empty.absurd(N.lt(0n,0n),Top.len.impossible(k,e))
    case x <> t: nonempty.top(t,x,h)

def take.all(xs: M.Limbs) -> {List.take(&2,U32,xs,B.Mag.len(xs)) == xs : M.Limbs}:
  match xs:
    case Nil{}: {==}
    case +x <> +t:
      Equal.cong(M.Limbs,M.Limbs,s => x <> s,List.take(&2,U32,t,B.Mag.len(t)),t,take.all(t))

def upper(+base: U32,+r: Nat,+xs: M.Limbs,er: {U32.to_nat(base) == r : Nat},pr: N.lt(0n,r),d: M.digits(base,xs)) ->
  N.lt(M.value(r,xs),S.place(r,B.Mag.len(xs))):
  +n = B.Mag.len(xs)
  +lo = List.take(&2,U32,xs,n)
  +eq = Equal.cong(M.Limbs,Nat,v => M.value(r,v),lo,xs,take.all(xs))
  %eq : N.lt(_,S.place(r,n))
  P.take.bound(base,r,n,xs,er,pr,d)

def lower(+r: Nat,+k: Nat,+xs: M.Limbs,+e: {B.Mag.len(xs) == 1n+k : Nat},h: M.top.ok(xs)) -> N.le(S.place(r,k),M.value(r,xs)):
  +v = U32.to_nat(B.Mag.top(xs))
  +p = S.place(r,k)
  +lo = M.value(r,List.take(&2,U32,xs,k))
  +prod = Nat.mul(v,p)
  +pv = N.succ_le_of_lt(0n,v,top.nonzero(xs,k,e,h))
  +h1 : N.le(p,prod) = (%N.one_mul(p) : N.le(_,prod); N.mul_le_mul_right(1n,v,p,pv))
  Sub.le.right(p,Nat.add(prod,lo),M.value(r,xs),Equal.sym(Nat,M.value(r,xs),Nat.add(prod,lo),Top.factor(r,k,xs,e)),
    N.le_trans(p,prod,Nat.add(prod,lo),h1,N.le_add_right(prod,lo)))

def place.le(+r: Nat,+j: Nat,k: Nat,+pr: N.lt(0n,r),h: N.le(j,k)) -> N.le(S.place(r,j),S.place(r,k)):
  match j k:
    case 0n 0n: {==}
    case 1n+ +x 0n: Empty.absurd(N.le(S.place(r,1n+x),1n),N.lt_irrefl(0n)(N.lt_of_lt_of_le(0n,1n+x,0n,{==},h)))
    case 0n 1n+ +y: N.succ_le_of_lt(0n,S.place(r,1n+y),P.positive(r,1n+y,pr))
    case 1n+ +x 1n+ +y:
      N.mul_le_mul_left(S.place(r,x),S.place(r,y),r,place.le(r,x,y,pr,N.le_of_succ_le_succ(x,y,h)))

def not.above(+r: Nat,+k: Nat,+j: Nat,+x: Nat,pr: N.lt(0n,r),lower: N.le(S.place(r,k),x),
  upper: N.lt(x,S.place(r,1n+j)),test: Bool,e: {Nat.is_lt(j,k) == test : Bool}) -> N.le(k,j):
  match test:
    case False{}: N.le_of_not_lt(j,k,e)
    case True{}:
      +p = S.place(r,k)
      +q = S.place(r,1n+j)
      +impossible = N.lt_of_le_of_lt(p,x,q,lower,upper)
      +le = place.le(r,1n+j,k,pr,N.succ_le_of_lt(j,k,e))
      Empty.absurd(N.le(k,j),N.lt_irrefl(q)(N.lt_of_le_of_lt(q,p,q,le,impossible)))

def same.from.bounds(+r: Nat,+k: Nat,+j: Nat,+x: Nat,+pr: N.lt(0n,r),
  lk: N.le(S.place(r,k),x),uk: N.lt(x,S.place(r,1n+k)),lj: N.le(S.place(r,j),x),uj: N.lt(x,S.place(r,1n+j))) -> {k == j : Nat}:
  N.le_antisymm(k,j,not.above(r,k,j,x,pr,lk,uj,Nat.is_lt(j,k),{==}),not.above(r,j,k,x,pr,lj,uk,Nat.is_lt(k,j),{==}))
