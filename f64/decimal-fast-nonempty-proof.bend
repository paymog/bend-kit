import Base
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-div10-proof.bend as D
import ./decimal-estimate-signed-proof.bend as Signed
import ./decimal-fast-clamp-proof.bend as Clamp
import bend-mathlib@0.8.0.0/nat.bend as N

def floors(+l: Nat,+h: Nat,+d: Nat,+a: Nat,+b: Nat,
    gap: N.le(Nat.add(a,Nat.mul(2n,d)),b),low: N.le(Nat.mul(l,d),a),high: N.lt(b,Nat.mul(1n+h,d))) -> N.le(2n+l,h):
  +x = Nat.mul(l,d)
  +u = Nat.mul(2n,d)
  +p = Nat.mul(2n+l,d)
  +q = Nat.mul(1n+h,d)
  +t = Nat.add(a,u)
  +commute = Equal.trans(Nat,p,Nat.add(u,x),Nat.add(x,u),N.add_mul(2n,l,d),N.add_comm(u,x))
  +a_le = Cell.le_left_at(p,Nat.add(x,u),t,commute,N.add_le_add_right(x,a,u,low))
  +lt = N.lt_of_le_of_lt(p,b,q,N.le_trans(p,t,b,a_le,gap),high)
  N.le_of_lt_succ(2n+l,h,N.lt_of_mul_lt_mul_right(2n+l,1n+h,d,lt))

def max_one(flag: Bool) -> N.le(Bool.pick(Nat,flag,1n,0n),1n):
  match flag:
    case True{}: {==}
    case False{}: {==}

def cap_succ(+x: Nat,+y: Nat,flag: Bool,e: {x == Clamp.select(flag,y) : Nat}) -> N.le(x,1n+y):
  match flag:
    case True{}: Cell.le_left_at(x,1n+y,1n+y,e,N.le_refl(1n+y))
    case False{}: Cell.le_left_at(x,y,1n+y,e,N.le_succ(y))

def chosen(+l: Nat,+h: Nat,+lo: Nat,+hi: Nat,+inc: Bool,+dec: Bool,
    low: {lo == Clamp.select(inc,l) : Nat},high: {Nat.add(hi,Bool.pick(Nat,dec,1n,0n)) == h : Nat},
    fit: N.le(2n+l,h)) -> N.le(lo,hi):
  +k = Bool.pick(Nat,dec,1n,0n)
  +v = Nat.add(1n+l,k)
  +w = Nat.add(1n+l,1n)
  +x = Nat.add(hi,k)
  +cap_v = Cell.le_right_at(v,w,2n+l,N.add_comm(1n+l,1n),N.add_le_add_left(k,1n,1n+l,max_one(dec)))
  +u = Cell.le_right_at(v,h,x,Equal.sym(Nat,x,h,high),N.le_trans(v,2n+l,h,cap_v,fit))
  N.le_trans(lo,1n+l,hi,cap_succ(lo,l,inc,low),Signed.cancel(1n+l,hi,k,u))

def span(+den: Nat,+unit: Nat,+a: Nat,+b: Nat,+m: Nat,+delta: Nat,
    lower: {a == Nat.mul(m,unit) : Nat},upper: {b == Nat.mul(Nat.add(m,delta),unit) : Nat},
    size: N.le(2n,delta),room: N.le(den,unit)) -> N.le(Nat.add(a,Nat.mul(2n,den)),b):
  +v = Nat.mul(m,unit)
  +x = Nat.mul(2n,den)
  +y = Nat.mul(2n,unit)
  +z = Nat.mul(delta,unit)
  +fit = N.le_trans(x,y,z,Cell.times_right_le(den,unit,2n,room),N.mul_le_mul_right(2n,delta,unit,size))
  +eq = Equal.trans(Nat,b,Nat.mul(Nat.add(m,delta),unit),Nat.add(v,z),upper,N.add_mul(m,delta,unit))
  Cell.le_left_at(Nat.add(a,x),Nat.add(v,x),b,Equal.cong(Nat,Nat,j => Nat.add(j,x),a,v,lower),
    Cell.le_right_at(Nat.add(v,x),Nat.add(v,z),b,Equal.sym(Nat,b,Nat.add(v,z),eq),N.add_le_add_left(x,z,v,fit)))
