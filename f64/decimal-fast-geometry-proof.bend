import Base
import ./decimal-fast-midpoint-operands-proof.bend as Operands
import ./decimal-fast-rational-ledger-proof.bend as Ledger
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-div10-proof.bend as D
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-large-shift-proof.bend as Large
import ./decimal-retained-proof.bend as Scale
import bend-mathlib@0.8.0.0/nat.bend as N

def sum_mul(+a: Nat,+b: Nat,+c: Nat,+m: Nat,e: {Nat.add(a,b) == m : Nat}) ->
    {Nat.add(Nat.mul(a,c),Nat.mul(b,c)) == Nat.mul(m,c) : Nat}:
  +p = Nat.add(a,b)
  +q = Nat.add(Nat.mul(a,c),Nat.mul(b,c))
  Equal.trans(Nat,q,Nat.mul(p,c),Nat.mul(m,c),Equal.sym(Nat,Nat.mul(p,c),q,N.add_mul(a,b,c)),
    Equal.cong(Nat,Nat,j => Nat.mul(j,c),p,m,e))

def after(+x: Nat,+r: Nat,+y: Nat,e: {Nat.add(x,r) == y : Nat},+pos: N.lt(0n,r)) -> N.lt(x,y):
  D.lt_at(x,Nat.add(x,0n),y,N.add_zero_sym(x),Floor.lt_right_at(Nat.add(x,0n),Nat.add(x,r),y,e,N.add_lt_add_left(0n,r,x,pos)))

def doubled(+a: Nat,+b: Nat,+r: Nat,+n: Nat,left: {Nat.add(a,r) == n : Nat},right: {Nat.add(n,r) == b : Nat}) ->
    {Nat.add(a,b) == Nat.mul(2n,n) : Nat}:
  +x = Nat.add(a,b)
  +y = Nat.add(a,Nat.add(n,r))
  +z = Nat.add(n,Nat.add(a,r))
  +t = Nat.add(n,n)
  +k = Nat.mul(2n,n)
  Equal.trans(Nat,x,y,k,Equal.cong(Nat,Nat,j => Nat.add(a,j),b,Nat.add(n,r),Equal.sym(Nat,Nat.add(n,r),b,right)),
    Equal.trans(Nat,y,z,k,Ledger.swap_sum(a,n,r),Equal.trans(Nat,z,t,k,Equal.cong(Nat,Nat,j => Nat.add(n,j),Nat.add(a,r),n,left),
      Equal.sym(Nat,k,t,Equal.cong(Nat,Nat,j => Nat.add(n,j),Nat.mul(1n,n),n,N.one_mul(n))))))
def symmetry(near: Bool,+a: Nat,+b: Nat,+m: Nat,+C: Nat,l: {Nat.add(a,Nat.mul(Operands.delta(near),C)) == m : Nat},
    h: {Nat.add(m,Nat.mul(2n,C)) == b : Nat}) -> {Bool.or(near,Nat.is_eq(Nat.add(a,b),Nat.mul(2n,m))) == True{} : Bool}:
  match near:
    case True{}: {==}
    case False{}:
      %Equal.sym(Nat,Nat.add(a,b),Nat.mul(2n,m),doubled(a,b,Nat.mul(2n,C),m,l,h)) : {Nat.is_eq(_,Nat.mul(2n,m)) == True{} : Bool}
      N.is_eq_refl(Nat.mul(2n,m))

type Geometry<-near: Bool,-a: Nat,-b: Nat,-mid: Nat,-d: Nat> is Data:
  Geometry{positive: N.lt(0n,a),left: N.lt(Nat.mul(a,2n),Nat.mul(2n,mid)),right: N.lt(Nat.mul(2n,mid),Nat.mul(b,2n)),
    gap: N.le(Nat.add(a,Nat.mul(2n,d)),b),symmetry: {Bool.or(near,Nat.is_eq(Nat.add(a,b),Nat.mul(2n,mid))) == True{} : Bool}}

def geometry(+near: Bool,+a: Nat,+b: Nat,+mid: Nat,+d: Nat,+C: Nat,+a_pos: N.lt(0n,a),+c_pos: N.lt(0n,C),unit: N.le(d,C),
    +lower: {Nat.add(a,Nat.mul(Operands.delta(near),C)) == mid : Nat},+upper: {Nat.add(mid,Nat.mul(2n,C)) == b : Nat}) -> Geometry<near,a,b,mid,d>:
  +p = Nat.mul(a,2n)
  +q = Nat.mul(mid,2n)
  +r = Nat.mul(2n,mid)
  +t = Nat.mul(b,2n)
  +l = after(a,Nat.mul(Operands.delta(near),C),mid,lower,Large.product_positive(Operands.delta(near),C,Operands.delta_pos(near),c_pos))
  +h = after(mid,Nat.mul(2n,C),b,upper,Large.product_positive(2n,C,{==},c_pos))
  +x = Nat.add(a,Nat.mul(2n,d))
  +y = Nat.add(a,Nat.mul(2n,C))
  +z = Nat.add(mid,Nat.mul(2n,C))
  +gap = N.le_trans(x,y,b,N.add_le_add_left(Nat.mul(2n,d),Nat.mul(2n,C),a,Cell.times_right_le(d,C,2n,unit)),
    Cell.le_right_at(y,z,b,upper,N.add_le_add_right(a,mid,Nat.mul(2n,C),N.le_of_lt(a,mid,l))))
  Geometry{a_pos,Floor.lt_right_at(p,q,r,N.mul_comm(mid,2n),Scale.scale_strict(a,mid,2n,{==},l)),
    D.lt_at(r,q,t,N.mul_comm(2n,mid),Scale.scale_strict(mid,b,2n,{==},h)),gap,symmetry(near,a,b,mid,C,lower,upper)}

def native(+near: Bool,+l: Nat,+h: Nat,+m: Nat,+d: Nat,+C: Nat,l_pos: N.lt(0n,l),+c_pos: N.lt(0n,C),unit: N.le(d,C),
    left: {Nat.add(l,Operands.delta(near)) == m : Nat},right: {h == 2n+m : Nat}) -> Geometry<near,Nat.mul(l,C),Nat.mul(h,C),Nat.mul(m,C),d>:
  +rise = Equal.trans(Nat,Nat.add(m,2n),2n+m,h,N.add_comm(m,2n),Equal.sym(Nat,h,2n+m,right))
  geometry(near,Nat.mul(l,C),Nat.mul(h,C),Nat.mul(m,C),d,C,Large.product_positive(l,C,l_pos,c_pos),c_pos,unit,
    sum_mul(l,Operands.delta(near),C,m,left),sum_mul(m,2n,C,h,rise))
