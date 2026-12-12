import Base
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shifted_num(+n: Nat,+k: Nat,+x: Nat,+out: Nat,+D: Nat,+C: Nat,+d: Nat,+bias: Nat,
    exp: {Nat.add(out,k) == x : Nat},eq: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) ->
    {Nat.mul(Nat.mul(Nat.mul(n,L.pow2(k)),L.pow2(out)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}:
  +a = L.pow2(k)
  +b = L.pow2(out)
  +g = Nat.add(out,k)
  +p = Nat.mul(a,b)
  +q = Nat.mul(b,a)
  +z = Nat.mul(C,Nat.mul(d,L.pow2(bias)))
  +prod : {p == L.pow2(x) : Nat} = Equal.trans(Nat,p,q,L.pow2(x),N.mul_comm(a,b),
    Equal.trans(Nat,q,L.pow2(g),L.pow2(x),Equal.sym(Nat,L.pow2(g),q,Field.pow2_add(out,k)),Equal.cong(Nat,Nat,L.pow2,g,x,exp)))
  %Equal.sym(Nat,Nat.mul(Nat.mul(n,a),b),Nat.mul(n,p),N.mul_assoc(n,a,b)) : {Nat.mul(_,D) == z : Nat}
  %Equal.sym(Nat,p,L.pow2(x),prod) : {Nat.mul(Nat.mul(n,_),D) == z : Nat}
  eq

def exact_product(+v: Nat,+w: Nat,+p: Nat,+d: Nat,+n: Nat,
    rank: {w == Nat.mul(v,p) : Nat},num: {Nat.mul(v,d) == n : Nat}) -> {Nat.add(Nat.mul(w,d),0n) == Nat.mul(n,p) : Nat}:
  +g = Nat.mul(w,d)
  +t = Nat.mul(Nat.mul(v,p),d)
  +u = Nat.mul(Nat.mul(v,d),p)
  +q = Nat.mul(n,p)
  Equal.trans(Nat,Nat.add(g,0n),g,q,N.add_zero(g),
    Equal.trans(Nat,g,t,q,Equal.cong(Nat,Nat,x => Nat.mul(x,d),w,Nat.mul(v,p),rank),
      Equal.trans(Nat,t,u,q,Big.product_order(v,p,d),Equal.cong(Nat,Nat,x => Nat.mul(x,p),Nat.mul(v,d),n,num))))
