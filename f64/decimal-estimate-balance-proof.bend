import Base
import ./decimal-limb-proof.bend as Big
import bend-mathlib@0.8.0.0/nat.bend as N

def sum_swap(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(Nat.add(a,c),b) : Nat}:
  +p = Nat.add(a,Nat.add(b,c))
  +q = Nat.add(a,Nat.add(c,b))
  Equal.trans(Nat,Nat.add(Nat.add(a,b),c),p,Nat.add(Nat.add(a,c),b),N.add_assoc(a,b,c),
    Equal.trans(Nat,p,q,Nat.add(Nat.add(a,c),b),Equal.cong(Nat,Nat,x => Nat.add(a,x),Nat.add(b,c),Nat.add(c,b),N.add_comm(b,c)),
      Equal.sym(Nat,Nat.add(Nat.add(a,c),b),q,N.add_assoc(a,c,b))))

def multiply_balance(+q: Nat,+r: Nat,+u: Nat,+x: Nat,+m: Nat,+a: Nat,+offset: Nat,
    rank: {Nat.add(Nat.mul(q,u),r) == Nat.mul(Nat.add(x,offset),m) : Nat}) ->
    {Nat.add(Nat.mul(Nat.mul(q,a),u),Nat.mul(r,a)) == Nat.add(Nat.mul(x,Nat.mul(m,a)),Nat.mul(offset,Nat.mul(m,a))) : Nat}:
  +p = Nat.mul(q,u)
  +l = Nat.add(p,r)
  +v = Nat.mul(m,a)
  +t = Nat.mul(Nat.add(x,offset),m)
  %Big.product_order(q,u,a) : {Nat.add(_,Nat.mul(r,a)) == Nat.add(Nat.mul(x,v),Nat.mul(offset,v)) : Nat}
  %N.add_mul(p,r,a) : {_ == Nat.add(Nat.mul(x,v),Nat.mul(offset,v)) : Nat}
  %N.add_mul(x,offset,v) : {Nat.mul(l,a) == _ : Nat}
  Equal.trans(Nat,Nat.mul(l,a),Nat.mul(t,a),Nat.mul(Nat.add(x,offset),v),Equal.cong(Nat,Nat,b => Nat.mul(b,a),l,t,rank),N.mul_assoc(Nat.add(x,offset),m,a))

def index_bias(+q: Nat,+k: Nat,+bias: Nat,+u: Nat,+r: Nat,+a: Nat,eq: {k == Nat.add(q,bias) : Nat}) ->
    {Nat.add(Nat.mul(Nat.mul(k,a),u),Nat.mul(r,a)) == Nat.add(Nat.add(Nat.mul(Nat.mul(q,a),u),Nat.mul(r,a)),Nat.mul(Nat.mul(bias,a),u)) : Nat}:
  +p = Nat.mul(q,a)
  +b = Nat.mul(bias,a)
  +d = Nat.mul(r,a)
  +r0 = Nat.mul(p,u)
  +r1 = Nat.mul(b,u)
  %Equal.sym(Nat,k,Nat.add(q,bias),eq) : {Nat.add(Nat.mul(Nat.mul(_,a),u),d) == Nat.add(Nat.add(r0,d),r1) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(q,bias),a),Nat.add(p,b),N.add_mul(q,bias,a)) : {Nat.add(Nat.mul(_,u),d) == Nat.add(Nat.add(r0,d),r1) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(p,b),u),Nat.add(r0,r1),N.add_mul(p,b,u)) : {Nat.add(_,d) == Nat.add(Nat.add(r0,d),r1) : Nat}
  sum_swap(r0,r1,d)

def affine(+q: Nat,+r: Nat,+u: Nat,+x: Nat,+m: Nat,+a: Nat,+offset: Nat,+k: Nat,+bias: Nat,
    division: {Nat.add(Nat.mul(q,u),r) == Nat.mul(Nat.add(x,offset),m) : Nat},index: {k == Nat.add(q,bias) : Nat}) ->
    {Nat.add(Nat.mul(Nat.mul(k,a),u),Nat.mul(r,a)) == Nat.add(Nat.mul(x,Nat.mul(m,a)),Nat.add(Nat.mul(offset,Nat.mul(m,a)),Nat.mul(Nat.mul(bias,a),u))) : Nat}:
  +kr = Nat.add(Nat.mul(Nat.mul(k,a),u),Nat.mul(r,a))
  +qr = Nat.add(Nat.mul(Nat.mul(q,a),u),Nat.mul(r,a))
  +m0 = Nat.mul(x,Nat.mul(m,a))
  +c0 = Nat.mul(offset,Nat.mul(m,a))
  +c1 = Nat.mul(Nat.mul(bias,a),u)
  +mid = Nat.add(Nat.add(m0,c0),c1)
  Equal.trans(Nat,kr,Nat.add(qr,c1),Nat.add(m0,Nat.add(c0,c1)),index_bias(q,k,bias,u,r,a,index),
    Equal.trans(Nat,Nat.add(qr,c1),mid,Nat.add(m0,Nat.add(c0,c1)),
      Equal.cong(Nat,Nat,b => Nat.add(b,c1),qr,Nat.add(m0,c0),multiply_balance(q,r,u,x,m,a,offset,division)),N.add_assoc(m0,c0,c1)))

def plus(+z: Nat,+x: Nat,+m: Nat,+a: Nat,+c: Nat,+u: Nat,+delta: Nat,+bias: Nat,
    affine: {z == Nat.add(Nat.mul(x,Nat.mul(m,a)),bias) : Nat},slope: {Nat.mul(m,a) == Nat.add(Nat.mul(c,u),delta) : Nat}) ->
    {z == Nat.add(Nat.mul(Nat.mul(x,c),u),Nat.add(Nat.mul(x,delta),bias)) : Nat}:
  +g = Nat.mul(c,u)
  +r = Nat.mul(x,delta)
  +p = Nat.mul(x,g)
  +left = Nat.mul(x,Nat.mul(m,a))
  +mid = Nat.mul(x,Nat.add(g,delta))
  +to = Nat.add(p,r)
  +expand = Equal.trans(Nat,left,mid,to,Equal.cong(Nat,Nat,j => Nat.mul(x,j),Nat.mul(m,a),Nat.add(g,delta),slope),N.mul_add(x,g,delta))
  Equal.trans(Nat,z,Nat.add(left,bias),Nat.add(Nat.mul(Nat.mul(x,c),u),Nat.add(r,bias)),affine,
    Equal.trans(Nat,Nat.add(left,bias),Nat.add(to,bias),Nat.add(Nat.mul(Nat.mul(x,c),u),Nat.add(r,bias)),
      Equal.cong(Nat,Nat,b => Nat.add(b,bias),left,to,expand),
      Equal.trans(Nat,Nat.add(to,bias),Nat.add(p,Nat.add(r,bias)),Nat.add(Nat.mul(Nat.mul(x,c),u),Nat.add(r,bias)),N.add_assoc(p,r,bias),
        Equal.cong(Nat,Nat,j => Nat.add(j,Nat.add(r,bias)),p,Nat.mul(Nat.mul(x,c),u),Equal.sym(Nat,Nat.mul(Nat.mul(x,c),u),p,N.mul_assoc(x,c,u))))))

def minus(+z: Nat,+x: Nat,+m: Nat,+a: Nat,+c: Nat,+u: Nat,+delta: Nat,+bias: Nat,
    rank: {z == Nat.add(Nat.mul(x,Nat.mul(m,a)),bias) : Nat},slope: {Nat.add(Nat.mul(m,a),delta) == Nat.mul(c,u) : Nat}) ->
    {Nat.add(z,Nat.mul(x,delta)) == Nat.add(Nat.mul(Nat.mul(x,c),u),bias) : Nat}:
  +p = Nat.mul(m,a)
  +q = Nat.mul(x,p)
  +r = Nat.mul(x,delta)
  +t = Nat.mul(x,Nat.add(p,delta))
  +w = Nat.mul(Nat.mul(x,c),u)
  +eq = Equal.trans(Nat,Nat.add(q,r),t,w,Equal.sym(Nat,t,Nat.add(q,r),N.mul_add(x,p,delta)),
    Equal.trans(Nat,t,Nat.mul(x,Nat.mul(c,u)),w,Equal.cong(Nat,Nat,j => Nat.mul(x,j),Nat.add(p,delta),Nat.mul(c,u),slope),
      Equal.sym(Nat,w,Nat.mul(x,Nat.mul(c,u)),N.mul_assoc(x,c,u))))
  Equal.trans(Nat,Nat.add(z,r),Nat.add(Nat.add(q,bias),r),Nat.add(w,bias),
    Equal.cong(Nat,Nat,j => Nat.add(j,r),z,Nat.add(q,bias),rank),
    Equal.trans(Nat,Nat.add(Nat.add(q,bias),r),Nat.add(Nat.add(q,r),bias),Nat.add(w,bias),
      sum_swap(q,bias,r),Equal.cong(Nat,Nat,j => Nat.add(j,bias),Nat.add(q,r),w,eq)))
