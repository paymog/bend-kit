import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-split-proof.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def len.impossible(+k: Nat,e: {0n == 1n+k : Nat}) -> Empty:
  N.lt_zero(0n)((%Equal.sym(Nat,0n,1n+k,e) : N.lt(0n,_); {==}))

def len.cons.tail(+k: Nat,+xs: M.Limbs,e: {1n+B.Mag.len(xs) == 1n+k : Nat}) -> {B.Mag.len(xs) == k : Nat}:
  N.succ_inj(B.Mag.len(xs),k,e)

def last(+k: Nat,+xs: M.Limbs,e: {B.Mag.len(xs) == 1n+k : Nat}) ->
  {List.drop(&2,U32,xs,k) == B.Mag.top(xs) <> Nil{} : M.Limbs}:
  match k xs:
    case 0n Nil{}: Empty.absurd({Nil{} == 0 <> Nil{} : M.Limbs},len.impossible(0n,e))
    case 1n+j Nil{}: Empty.absurd({Nil{} == 0 <> Nil{} : M.Limbs},len.impossible(1n+j,e))
    case 0n x <> Nil{}: {==}
    case 0n x <> y <> ys:
      Empty.absurd({x <> y <> ys == B.Mag.top(x <> y <> ys) <> Nil{} : M.Limbs},len.impossible(B.Mag.len(ys),Equal.sym(Nat,1n+B.Mag.len(ys),0n,len.cons.tail(0n,y <> ys,e))))
    case 1n+j x <> Nil{}:
      Empty.absurd({Nil{} == x <> Nil{} : M.Limbs},len.impossible(j,len.cons.tail(1n+j,Nil{},e)))
    case 1n+j x <> y <> ys: last(j,y <> ys,len.cons.tail(1n+j,y <> ys,e))

def single(+r: Nat,+x: U32) -> {M.value(r,x <> Nil{}) == U32.to_nat(x) : Nat}:
  +n = U32.to_nat(x)
  %Equal.sym(Nat,Nat.mul(r,0n),0n,N.mul_zero(r)) : {Nat.add(n,_) == n : Nat}
  N.add_zero(n)

def leading(+r: Nat,+k: Nat,+xs: M.Limbs,e: {B.Mag.len(xs) == 1n+k : Nat}) ->
  {M.value(r,List.drop(&2,U32,xs,k)) == U32.to_nat(B.Mag.top(xs)) : Nat}:
  +t = B.Mag.top(xs)
  Equal.trans(Nat,M.value(r,List.drop(&2,U32,xs,k)),M.value(r,t <> Nil{}),U32.to_nat(t),
    Equal.cong(M.Limbs,Nat,v => M.value(r,v),List.drop(&2,U32,xs,k),t <> Nil{},last(k,xs,e)),single(r,t))

def factor(+r: Nat,+k: Nat,+xs: M.Limbs,e: {B.Mag.len(xs) == 1n+k : Nat}) ->
  {M.value(r,xs) == Nat.add(Nat.mul(U32.to_nat(B.Mag.top(xs)),S.place(r,k)),M.value(r,List.take(&2,U32,xs,k))) : Nat}:
  +p = S.place(r,k)
  +lo = M.value(r,List.take(&2,U32,xs,k))
  +hi = M.value(r,List.drop(&2,U32,xs,k))
  +top = U32.to_nat(B.Mag.top(xs))
  +mid = Nat.add(lo,Nat.mul(p,top))
  +out = Nat.add(Nat.mul(top,p),lo)
  Equal.trans(Nat,M.value(r,xs),Nat.add(lo,Nat.mul(p,hi)),out,S.split(r,k,xs),
    Equal.trans(Nat,Nat.add(lo,Nat.mul(p,hi)),mid,out,Equal.cong(Nat,Nat,z => Nat.add(lo,Nat.mul(p,z)),hi,top,leading(r,k,xs,e)),
      Equal.trans(Nat,mid,Nat.add(Nat.mul(p,top),lo),out,N.add_comm(lo,Nat.mul(p,top)),
        Equal.cong(Nat,Nat,z => Nat.add(z,lo),Nat.mul(p,top),Nat.mul(top,p),N.mul_comm(p,top)))))
