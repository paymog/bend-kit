import Base
import ./decimal-midpoint-transfer-proof.bend as Move
import ./decimal-reader-rational-scale-proof.bend as Ratio
import ./decimal-reader-grid-proof.bend as G
import ./decimal-estimate-room-proof.bend as Pow
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def regroup(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> {Nat.mul(Nat.mul(a,b),Nat.mul(c,d)) == Nat.mul(Nat.mul(a,d),Nat.mul(b,c)) : Nat}:
  +x = Nat.mul(c,d)
  +y = Nat.mul(d,c)
  +p = Nat.mul(a,b)
  +z = Nat.mul(Nat.mul(a,d),Nat.mul(b,c))
  Equal.trans(Nat,Nat.mul(p,x),Nat.mul(p,y),z,Equal.cong(Nat,Nat,t => Nat.mul(p,t),x,y,N.mul_comm(c,d)),Ratio.pair_product(a,b,d,c))

def scaled(+n: Nat,+d: Nat,+a: Nat,+b: Nat,+C: Nat,+D: Nat,+j: Nat,+V: Nat,
    value: {Nat.mul(Nat.mul(n,a),D) == Nat.mul(C,Nat.mul(d,b)) : Nat}) ->
    {Nat.mul(Nat.mul(n,j),Nat.mul(a,Nat.mul(D,V))) == Nat.mul(Nat.mul(C,V),Nat.mul(Nat.mul(d,j),b)) : Nat}:
  +r = Nat.mul(n,j)
  +p = Nat.mul(a,D)
  +q = Nat.mul(d,b)
  +u = Nat.mul(C,j)
  +x = Nat.mul(Nat.mul(r,p),V)
  +y = Nat.mul(Nat.mul(u,q),V)
  +z = Nat.mul(u,Nat.mul(q,V))
  +v = Nat.mul(Nat.mul(C,V),Nat.mul(j,q))
  +w = Nat.mul(Nat.mul(C,V),Nat.mul(Nat.mul(d,j),b))
  +first = Equal.cong(Nat,Nat,t => Nat.mul(r,t),Nat.mul(a,Nat.mul(D,V)),Nat.mul(p,V),
    Equal.sym(Nat,Nat.mul(p,V),Nat.mul(a,Nat.mul(D,V)),N.mul_assoc(a,D,V)))
  +bal = Equal.trans(Nat,Nat.mul(C,q),Nat.mul(Nat.mul(n,a),D),Nat.mul(n,p),Equal.sym(Nat,Nat.mul(Nat.mul(n,a),D),Nat.mul(C,q),value),N.mul_assoc(n,a,D))
  +second = Equal.trans(Nat,Nat.mul(r,Nat.mul(p,V)),x,y,Equal.sym(Nat,x,Nat.mul(r,Nat.mul(p,V)),N.mul_assoc(r,p,V)),
    Equal.cong(Nat,Nat,t => Nat.mul(t,V),Nat.mul(r,p),Nat.mul(u,q),Move.derived(j,n,q,C,p,bal)))
  +third = Equal.trans(Nat,y,z,v,N.mul_assoc(u,q,V),regroup(C,j,q,V))
  +last = Equal.cong(Nat,Nat,t => Nat.mul(Nat.mul(C,V),t),Nat.mul(j,q),Nat.mul(Nat.mul(d,j),b),
    Equal.trans(Nat,Nat.mul(j,q),Nat.mul(Nat.mul(j,d),b),Nat.mul(Nat.mul(d,j),b),Equal.sym(Nat,Nat.mul(Nat.mul(j,d),b),Nat.mul(j,q),N.mul_assoc(j,d,b)),
      Equal.cong(Nat,Nat,t => Nat.mul(t,b),Nat.mul(j,d),Nat.mul(d,j),N.mul_comm(j,d))))
  Equal.trans(Nat,Nat.mul(r,Nat.mul(a,Nat.mul(D,V))),Nat.mul(r,Nat.mul(p,V)),w,first,
    Equal.trans(Nat,Nat.mul(r,Nat.mul(p,V)),y,w,second,Equal.trans(Nat,y,v,w,third,last)))

def ordered(+even: Bool,+n: Nat,+d: Nat,+m: Nat,+j: Nat,+a: Nat,+b: Nat,+C: Nat,+D: Nat,+U: Nat,+V: Nat,
    ap: N.lt(0n,a),bp: N.lt(0n,b),dp: N.lt(0n,d),jp: N.lt(0n,j),Dp: N.lt(0n,D),Vp: N.lt(0n,V),
    value: {Nat.mul(Nat.mul(n,a),D) == Nat.mul(C,Nat.mul(d,b)) : Nat},
    cut: {Nat.mul(Nat.mul(m,a),V) == Nat.mul(U,Nat.mul(j,b)) : Nat},
    le: Move.below(even,Nat.mul(n,j),Nat.mul(m,d))) -> Move.below(even,Nat.mul(C,V),Nat.mul(U,D)):
  +x = Nat.mul(n,j)
  +y = Nat.mul(m,d)
  +f = Nat.mul(a,Nat.mul(D,V))
  +g = Nat.mul(Nat.mul(d,j),b)
  +g0 = Nat.mul(Nat.mul(j,d),b)
  +l = Nat.mul(C,V)
  +r = Nat.mul(U,D)
  +fp = G.mul_pos(a,Nat.mul(D,V),ap,G.mul_pos(D,V,Dp,Vp))
  +gp = G.mul_pos(Nat.mul(d,j),b,G.mul_pos(d,j,dp,jp),bp)
  +left = scaled(n,d,a,b,C,D,j,V,value)
  +swap_f = Equal.cong(Nat,Nat,t => Nat.mul(y,Nat.mul(a,t)),Nat.mul(D,V),Nat.mul(V,D),N.mul_comm(D,V))
  +swap_g = Equal.cong(Nat,Nat,t => Nat.mul(r,Nat.mul(t,b)),Nat.mul(j,d),Nat.mul(d,j),N.mul_comm(j,d))
  +right = Equal.trans(Nat,Nat.mul(y,f),Nat.mul(y,Nat.mul(a,Nat.mul(V,D))),Nat.mul(r,g),swap_f,
    Equal.trans(Nat,Nat.mul(y,Nat.mul(a,Nat.mul(V,D))),Nat.mul(r,g0),Nat.mul(r,g),scaled(m,j,a,b,U,V,d,D,cut),swap_g))
  Move.cancel(even,l,r,g,gp,Move.transport(even,Nat.mul(x,f),Nat.mul(y,f),Nat.mul(l,g),Nat.mul(r,g),left,right,Move.lift(even,x,y,f,fp,le)))

def boundary(+coef: Nat,+p: Nat,+x: Nat,+v: Nat,+u: Nat,+j: Nat,+b: Nat,
    exp: {Nat.add(Nat.add(p,x),v) == Nat.add(u,Nat.add(j,b)) : Nat}) ->
    {Nat.mul(Nat.mul(Nat.mul(coef,L.pow2(p)),L.pow2(x)),L.pow2(v)) ==
      Nat.mul(Nat.mul(coef,L.pow2(u)),Nat.mul(L.pow2(j),L.pow2(b))) : Nat}:
  +P = L.pow2(p)
  +X = L.pow2(x)
  +V = L.pow2(v)
  +U = L.pow2(u)
  +J = L.pow2(j)
  +B = L.pow2(b)
  +lhs = Nat.mul(Nat.mul(Nat.mul(coef,P),X),V)
  +mid = Nat.mul(coef,Nat.mul(Nat.mul(P,X),V))
  +rhs = Nat.mul(Nat.mul(coef,U),Nat.mul(J,B))
  +c = Nat.mul(Nat.mul(P,X),V)
  +d = Nat.mul(U,Nat.mul(J,B))
  +v1 = L.pow2(Nat.add(Nat.add(p,x),v))
  +v2 = L.pow2(Nat.add(u,Nat.add(j,b)))
  +left = Equal.trans(Nat,c,Nat.mul(L.pow2(Nat.add(p,x)),V),v1,Equal.cong(Nat,Nat,t => Nat.mul(t,V),Nat.mul(P,X),L.pow2(Nat.add(p,x)),Pow.split_power(p,x,Nat.add(p,x),{==})),
    Pow.split_power(Nat.add(p,x),v,Nat.add(Nat.add(p,x),v),{==}))
  +right = Equal.trans(Nat,d,Nat.mul(U,L.pow2(Nat.add(j,b))),v2,Equal.cong(Nat,Nat,t => Nat.mul(U,t),Nat.mul(J,B),L.pow2(Nat.add(j,b)),Pow.split_power(j,b,Nat.add(j,b),{==})),
    Pow.split_power(u,Nat.add(j,b),Nat.add(u,Nat.add(j,b)),{==}))
  +eq = Equal.trans(Nat,c,v1,d,left,Equal.trans(Nat,v1,v2,d,Equal.cong(Nat,Nat,L.pow2,Nat.add(Nat.add(p,x),v),Nat.add(u,Nat.add(j,b)),exp),Equal.sym(Nat,d,v2,right)))
  Equal.trans(Nat,lhs,Nat.mul(Nat.mul(coef,P),Nat.mul(X,V)),rhs,N.mul_assoc(Nat.mul(coef,P),X,V),
    Equal.trans(Nat,Nat.mul(Nat.mul(coef,P),Nat.mul(X,V)),Nat.mul(coef,Nat.mul(P,Nat.mul(X,V))),rhs,N.mul_assoc(coef,P,Nat.mul(X,V)),
      Equal.trans(Nat,Nat.mul(coef,Nat.mul(P,Nat.mul(X,V))),mid,rhs,
        Equal.cong(Nat,Nat,t => Nat.mul(coef,t),Nat.mul(P,Nat.mul(X,V)),c,Equal.sym(Nat,c,Nat.mul(P,Nat.mul(X,V)),N.mul_assoc(P,X,V))),
        Equal.trans(Nat,mid,Nat.mul(coef,d),rhs,Equal.cong(Nat,Nat,t => Nat.mul(coef,t),c,d,eq),
          Equal.sym(Nat,rhs,Nat.mul(coef,d),N.mul_assoc(coef,U,Nat.mul(J,B)))))))

def zero(+n: Nat,+d: Nat,+C: Nat,+D: Nat,+p: Nat,+x: Nat,+v: Nat,+b: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),
    ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(b))) : Nat},
    exp: {Nat.add(Nat.add(p,x),v) == Nat.add(0n,Nat.add(1n,b)) : Nat},
    le: N.le(Nat.mul(n,2n),Nat.mul(Nat.mul(1n,L.pow2(p)),d))) ->
    N.le(Nat.mul(C,L.pow2(v)),Nat.mul(Nat.mul(1n,L.pow2(0n)),D)):
  ordered(True{},n,d,Nat.mul(1n,L.pow2(p)),2n,L.pow2(x),L.pow2(b),C,D,Nat.mul(1n,L.pow2(0n)),L.pow2(v),
    Field.pow2_pos(x),Field.pow2_pos(b),dp,{==},Dp,Field.pow2_pos(v),ratio,boundary(1n,p,x,v,0n,1n,b,exp),le)

def overflow(+n: Nat,+d: Nat,+C: Nat,+D: Nat,+coef: Nat,+p: Nat,+x: Nat,+u: Nat,+j: Nat,+b: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),
    ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(b))) : Nat},
    exp: {Nat.add(Nat.add(p,x),0n) == Nat.add(u,Nat.add(j,b)) : Nat},
    le: N.le(Nat.mul(Nat.mul(coef,L.pow2(p)),d),Nat.mul(n,L.pow2(j)))) ->
    N.le(Nat.mul(Nat.mul(coef,L.pow2(u)),D),Nat.mul(C,L.pow2(0n))):
  ordered(True{},Nat.mul(coef,L.pow2(p)),L.pow2(j),n,d,L.pow2(x),L.pow2(b),Nat.mul(coef,L.pow2(u)),L.pow2(0n),C,D,
    Field.pow2_pos(x),Field.pow2_pos(b),Field.pow2_pos(j),dp,Field.pow2_pos(0n),Dp,boundary(coef,p,x,0n,u,j,b,exp),ratio,le)
