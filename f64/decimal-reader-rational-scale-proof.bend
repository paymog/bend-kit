import Base
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def pair_product(+x: Nat,+y: Nat,+u: Nat,+v: Nat) ->
    {Nat.mul(Nat.mul(x,y),Nat.mul(u,v)) == Nat.mul(Nat.mul(x,u),Nat.mul(y,v)) : Nat}:
  +a = Nat.mul(x,y)
  +b = Nat.mul(x,u)
  +c = Nat.mul(y,v)
  %Equal.sym(Nat,Nat.mul(a,Nat.mul(u,v)),Nat.mul(Nat.mul(a,u),v),Equal.sym(Nat,Nat.mul(Nat.mul(a,u),v),Nat.mul(a,Nat.mul(u,v)),N.mul_assoc(a,u,v))) :
    {_ == Nat.mul(b,c) : Nat}
  %Equal.sym(Nat,Nat.mul(b,c),Nat.mul(Nat.mul(b,y),v),Equal.sym(Nat,Nat.mul(Nat.mul(b,y),v),Nat.mul(b,c),N.mul_assoc(b,y,v))) :
    {Nat.mul(Nat.mul(a,u),v) == _ : Nat}
  Equal.cong(Nat,Nat,t => Nat.mul(t,v),Nat.mul(a,u),Nat.mul(b,y),Big.product_order(x,y,u))

def product_at(+a: Nat,+b: Nat,+c: Nat,+d: Nat,exp: {Nat.add(a,b) == Nat.add(c,d) : Nat}) ->
    {Nat.mul(L.pow2(a),L.pow2(b)) == Nat.mul(L.pow2(c),L.pow2(d)) : Nat}:
  +w = L.pow2(Nat.add(a,b))
  +t = L.pow2(Nat.add(c,d))
  Equal.trans(Nat,Nat.mul(L.pow2(a),L.pow2(b)),w,Nat.mul(L.pow2(c),L.pow2(d)),
    Equal.sym(Nat,w,Nat.mul(L.pow2(a),L.pow2(b)),Field.pow2_add(a,b)),
    Equal.trans(Nat,w,t,Nat.mul(L.pow2(c),L.pow2(d)),Equal.cong(Nat,Nat,L.pow2,Nat.add(a,b),Nat.add(c,d),exp),Field.pow2_add(c,d)))

def left_product(+C: Nat,+P: Nat,+f: Nat,+a: Nat,+s: Nat,+t: Nat) ->
    {Nat.mul(Nat.mul(Nat.mul(Nat.mul(C,f),a),s),Nat.mul(P,t)) == Nat.mul(Nat.mul(C,Nat.mul(P,f)),Nat.mul(Nat.mul(a,s),t)) : Nat}:
  +u = Nat.mul(C,f)
  +v = Nat.mul(a,s)
  %Equal.sym(Nat,Nat.mul(Nat.mul(u,a),s),Nat.mul(u,v),N.mul_assoc(u,a,s)) : {Nat.mul(_,Nat.mul(P,t)) == Nat.mul(Nat.mul(C,Nat.mul(P,f)),Nat.mul(v,t)) : Nat}
  +src = Nat.mul(Nat.mul(u,v),Nat.mul(P,t))
  +mid = Nat.mul(Nat.mul(u,P),Nat.mul(v,t))
  +dst = Nat.mul(Nat.mul(C,Nat.mul(P,f)),Nat.mul(v,t))
  Equal.trans(Nat,src,mid,dst,pair_product(u,v,P,t),
    Equal.cong(Nat,Nat,r => Nat.mul(r,Nat.mul(v,t)),Nat.mul(u,P),Nat.mul(C,Nat.mul(P,f)),
      Equal.trans(Nat,Nat.mul(u,P),Nat.mul(Nat.mul(C,P),f),Nat.mul(C,Nat.mul(P,f)),Big.product_order(C,f,P),N.mul_assoc(C,P,f))))

def right_product(+C: Nat,+P: Nat,+f: Nat,+b: Nat,+u: Nat) ->
    {Nat.mul(C,Nat.mul(Nat.mul(Nat.mul(P,f),b),u)) == Nat.mul(Nat.mul(C,Nat.mul(P,f)),Nat.mul(b,u)) : Nat}:
  +v = Nat.mul(P,f)
  Equal.trans(Nat,Nat.mul(C,Nat.mul(Nat.mul(v,b),u)),Nat.mul(C,Nat.mul(v,Nat.mul(b,u))),Nat.mul(Nat.mul(C,v),Nat.mul(b,u)),
    Equal.cong(Nat,Nat,x => Nat.mul(C,x),Nat.mul(Nat.mul(v,b),u),Nat.mul(v,Nat.mul(b,u)),N.mul_assoc(v,b,u)),
    Equal.sym(Nat,Nat.mul(Nat.mul(C,v),Nat.mul(b,u)),Nat.mul(C,Nat.mul(v,Nat.mul(b,u))),N.mul_assoc(C,v,Nat.mul(b,u))))

def conservation(+C: Nat,+P: Nat,+f: Nat,+n: Nat,+d: Nat,+a: Nat,+b: Nat,+x: Nat,+m: Nat,+bias: Nat,
    num: {n == Nat.mul(Nat.mul(C,f),L.pow2(a)) : Nat},den: {d == Nat.mul(Nat.mul(P,f),L.pow2(b)) : Nat},
    exp: {Nat.add(Nat.add(a,x),m) == Nat.add(b,bias) : Nat}) ->
    {Nat.mul(Nat.mul(n,L.pow2(x)),Nat.mul(P,L.pow2(m))) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}:
  +A = L.pow2(a)
  +B = L.pow2(b)
  +X = L.pow2(x)
  +M = L.pow2(m)
  +K = L.pow2(bias)
  +u = Nat.mul(Nat.mul(C,f),A)
  +v = Nat.mul(Nat.mul(P,f),B)
  +z = Nat.mul(C,Nat.mul(P,f))
  +w = Nat.mul(Nat.mul(A,X),M)
  +r = Nat.mul(B,K)
  +eq : {w == r : Nat} = (%Field.pow2_add(a,x) : {Nat.mul(_,M) == r : Nat}; product_at(Nat.add(a,x),m,b,bias,exp))
  %Equal.sym(Nat,n,u,num) : {Nat.mul(Nat.mul(_,X),Nat.mul(P,M)) == Nat.mul(C,Nat.mul(d,K)) : Nat}
  %Equal.sym(Nat,d,v,den) : {Nat.mul(Nat.mul(u,X),Nat.mul(P,M)) == Nat.mul(C,Nat.mul(_,K)) : Nat}
  Equal.trans(Nat,Nat.mul(Nat.mul(u,X),Nat.mul(P,M)),Nat.mul(z,w),Nat.mul(C,Nat.mul(v,K)),left_product(C,P,f,A,X,M),
    Equal.trans(Nat,Nat.mul(z,w),Nat.mul(z,r),Nat.mul(C,Nat.mul(v,K)),Equal.cong(Nat,Nat,t => Nat.mul(z,t),w,r,eq),
      Equal.sym(Nat,Nat.mul(C,Nat.mul(v,K)),Nat.mul(z,r),right_product(C,P,f,B,K))))
