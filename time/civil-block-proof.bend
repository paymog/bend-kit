import Base
import ./civil-year-proof.bend as Y
import ./civil-cycle-proof.bend as C
import ./duration-carry-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def residual(+k: Nat,+c: Nat,+j: Nat,+d: Nat) -> Nat:
  Nat.add(Nat.sub(k,c),Nat.add(Nat.mul(j,365n),d))

def pack.shift(+b: Nat,+k: Nat,+c: Nat,+v: Nat,+z: Nat,h: N.le(c,k),
  e: {Nat.add(z,c) == Nat.add(Nat.mul(1n+b,k),v) : Nat}) -> {z == A.pack(b,k,Nat.add(Nat.sub(k,c),v)) : Nat}:
  +p = Nat.sub(k,c)
  +m = Nat.mul(b,k)
  +x = Nat.add(Nat.add(p,v),m)
  +rhs = Nat.add(Nat.mul(1n+b,k),v)
  +f = Equal.trans(Nat,Nat.add(x,c),Nat.add(Nat.add(Nat.add(p,v),c),m),rhs,
    A.swap_tail(Nat.add(p,v),m,c),
    Equal.trans(Nat,Nat.add(Nat.add(Nat.add(p,v),c),m),Nat.add(Nat.add(Nat.add(p,c),v),m),rhs,
      Y.add.left(m,Nat.add(Nat.add(p,v),c),Nat.add(Nat.add(p,c),v),A.swap_tail(p,v,c)),
      Equal.trans(Nat,Nat.add(Nat.add(Nat.add(p,c),v),m),Nat.add(Nat.add(k,v),m),rhs,
        Y.add.left(m,Nat.add(Nat.add(p,c),v),Nat.add(k,v),Y.add.left(v,Nat.add(p,c),k,N.sub_add_cancel(k,c,h))),
        Equal.trans(Nat,Nat.add(Nat.add(k,v),m),Nat.add(Nat.add(k,m),v),rhs,A.swap_tail(k,v,m),
          Y.add.left(v,Nat.add(k,m),Nat.mul(1n+b,k),{==})))))
  Y.add.cancel(z,x,c,Equal.trans(Nat,Nat.add(z,c),rhs,Nat.add(x,c),e,Equal.sym(Nat,Nat.add(x,c),rhs,f)))

def residual.bound(+k: Nat,+c: Nat,+j: Nat,+d: Nat,hk: N.le(Nat.sub(k,c),96n),hj: N.lt(j,4n),hd: N.le(d,365n)) ->
  N.le(residual(k,c,j,d),1556n):
  +v = Nat.mul(j,365n)
  +hs = N.mul_le_mul_right(j,3n,365n,N.le_of_lt_succ(j,3n,hj))
  N.add_le_add(Nat.sub(k,c),Nat.add(v,d),96n,1460n,hk,N.add_le_add(v,d,1095n,365n,hs,hd))

def short.case(ok: Bool,+k: Nat,+c: Nat,+j: Nat,+d: Nat,e: {Nat.is_lt(d,365n) == ok : Bool},hd: N.le(d,365n),
  leap: {d == 365n : Nat} -> {j == 3n : Nat},h: N.lt(residual(k,c,j,d),1460n)) -> N.lt(d,365n):
  match ok:
    case True{}: e
    case False{}:
      +same = N.le_antisymm(d,365n,hd,N.le_of_not_lt(d,365n,e))
      +three = leap(same)
      +contra : N.lt(Nat.add(Nat.sub(k,c),1460n),1460n) =
        (%same : N.lt(residual(k,c,3n,_),1460n); %three : N.lt(residual(k,c,_,d),1460n); h)
      Empty.absurd(N.lt(d,365n),N.lt_irrefl(1460n)(N.lt_of_le_of_lt(1460n,Nat.add(Nat.sub(k,c),1460n),1460n,N.le_add_left(1460n,Nat.sub(k,c)),contra)))

def long(d: Nat,+k: Nat,+c: Nat,+j: Nat,hk: N.le(Nat.sub(k,c),96n),hj: N.lt(j,4n),h: N.le(1460n,residual(k,c,j,d))) -> N.le(1n,d):
  match d:
    case 0n:
      +v = Nat.mul(j,365n)
      +p = N.mul_le_mul_right(j,3n,365n,N.le_of_lt_succ(j,3n,hj))
      +v0 : N.le(Nat.add(v,0n),1095n) = (%Equal.sym(Nat,Nat.add(v,0n),v,N.add_zero(v)) : N.le(_,1095n); p)
      +le = N.add_le_add(Nat.sub(k,c),Nat.add(v,0n),96n,1095n,hk,v0)
      Empty.absurd(N.le(1n,0n),N.lt_irrefl(1460n)(N.lt_of_le_of_lt(1460n,1191n,1460n,N.le_trans(1460n,residual(k,c,j,0n),1191n,h,le),{==})))
    case 1n+p: N.succ_le_succ(0n,p,N.zero_le(p))

def block(+k: Nat,+c: Nat,+j: Nat,+d: Nat,+z: Nat,hc: N.le(c,k),+hk: N.le(Nat.sub(k,c),96n),+hj: N.lt(j,4n),+hd: N.le(d,365n),
  leap: {d == 365n : Nat} -> {j == 3n : Nat},e: {Nat.add(z,c) == Nat.add(Nat.mul(1461n,k),Nat.add(Nat.mul(j,365n),d)) : Nat}) -> C.Block<1460n,k,z,d>:
  +r = residual(k,c,j,d)
  +bound = N.lt_of_le_of_lt(r,1556n,2920n,residual.bound(k,c,j,d,hk,hj,hd),{==})
  +packed = pack.shift(1460n,k,c,Nat.add(Nat.mul(j,365n),d),z,hc,e)
  C.block.case(Nat.is_lt(r,1460n),1460n,k,r,z,d,{==},bound,packed,
    h => short.case(Nat.is_lt(d,365n),k,c,j,d,{==},hd,leap,h),h => long(d,k,c,j,hk,hj,h),hd)
