import Base
import ./decimal-fast-floor-join-proof.bend as Join
import ./decimal-fast-entry-room-proof.bend as Room
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-div10-proof.bend as D
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-limb-proof.bend as Big
import ./round-clz-proof.bend as Clz
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def attach(+a: Nat,+b: Nat,+r: Nat,+x: Nat,+n: Nat,rank: {L.pow2(b) == x : Nat},sum: {Nat.add(a,b) == n : Nat}) ->
    {Nat.mul(L.pow2(a),Nat.mul(x,r)) == Nat.mul(L.pow2(n),r) : Nat}:
  %rank : {Nat.mul(L.pow2(a),Nat.mul(_,r)) == Nat.mul(L.pow2(n),r) : Nat}
  Room.power_product(a,b,n,r,sum)

def shifted(+cap: Nat,+s: U32,+e: Nat,+D0: Nat,+d: Nat,+k: Nat,block: {L.pow2(k) == Product.block(cap) : Nat},
    den: {d == Nat.mul(L.pow2(e),D0) : Nat}) -> {Join.denom(cap,s,d) == Nat.mul(L.pow2(Nat.add(Nat.add(U32.to_nat(s),k),e)),D0) : Nat}:
  +u = U32.to_nat(s)
  +t = Product.block(cap)
  +b = Nat.add(u,k)
  +a = Join.denom(cap,s,d)
  +x = Nat.mul(L.pow2(b),d)
  +y = Nat.mul(L.pow2(b),Nat.mul(L.pow2(e),D0))
  Equal.trans(Nat,a,x,Nat.mul(L.pow2(Nat.add(b,e)),D0),attach(u,k,d,t,b,block,{==}),
    Equal.trans(Nat,x,y,Nat.mul(L.pow2(Nat.add(b,e)),D0),Equal.cong(Nat,Nat,j => Nat.mul(L.pow2(b),j),d,Nat.mul(L.pow2(e),D0),den),
      Room.power_product(b,e,Nat.add(b,e),D0,{==})))

def halve(+cap: Nat,+s: U32,+d: Nat,room: N.le(1n,U32.to_nat(s))) ->
    {Nat.mul(2n,Join.denom(cap,U32.sub(s,1),d)) == Join.denom(cap,s,d) : Nat}:
  +m = U32.to_nat(U32.sub(s,1))
  +t = U32.to_nat(s)
  +b = Nat.mul(Product.block(cap),d)
  +sum = Equal.trans(Nat,Nat.add(1n,m),Nat.add(m,1n),t,N.add_comm(1n,m),Offset.difference(s,1,room))
  Room.power_product(1n,m,t,b,sum)

def factor(+a: Nat,+b: Nat,+d: Nat) -> {Nat.mul(a,Nat.mul(b,d)) == Nat.mul(b,Nat.mul(a,d)) : Nat}:
  Equal.trans(Nat,Nat.mul(a,Nat.mul(b,d)),Nat.mul(Nat.mul(a,b),d),Nat.mul(b,Nat.mul(a,d)),
    Equal.sym(Nat,Nat.mul(Nat.mul(a,b),d),Nat.mul(a,Nat.mul(b,d)),N.mul_assoc(a,b,d)),Cell.mul_twice(a,b,d))

def center_bound(+n: Nat,+d: Nat,+q: Nat,+h: Nat,+wide: Nat,d_eq: {Nat.mul(2n,q) == d : Nat},w_eq: {Nat.mul(2n,h) == wide : Nat},
    fit: N.lt(n,Nat.mul(h,d))) -> N.lt(n,Nat.mul(wide,q)):
  +p = Nat.mul(h,d)
  +x = Nat.mul(h,Nat.mul(2n,q))
  +y = Nat.mul(Nat.mul(2n,h),q)
  +z = Nat.mul(wide,q)
  +eq = Equal.trans(Nat,p,x,z,Equal.cong(Nat,Nat,j => Nat.mul(h,j),d,Nat.mul(2n,q),Equal.sym(Nat,Nat.mul(2n,q),d,d_eq)),
    Equal.trans(Nat,x,y,z,Equal.sym(Nat,y,x,Cell.mul_twice(2n,h,q)),Equal.cong(Nat,Nat,j => Nat.mul(j,q),Nat.mul(2n,h),wide,w_eq)))
  Floor.lt_right_at(n,p,z,eq,fit)

def unit(+D0: Nat,+n: Nat,+d: Nat,+u: Nat,+v: Nat,rank: {d == Nat.mul(L.pow2(u),D0) : Nat},
    space: N.le(u,v),low: N.le(Nat.mul(L.pow2(v),D0),n)) -> N.le(d,n):
  Cell.le_left_at(d,Nat.mul(L.pow2(u),D0),n,rank,
    N.le_trans(Nat.mul(L.pow2(u),D0),Nat.mul(L.pow2(v),D0),n,N.mul_le_mul_right(L.pow2(u),L.pow2(v),D0,Clz.pow_le(u,v,space)),low))
