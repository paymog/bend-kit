import Base
import ./decimal-fast-floor-scale-proof.bend as Scale
import ./decimal-fast-geometry-proof.bend as Geometry
import ./decimal-fast-rational-proof.bend as Rational
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-large-shift-proof.bend as Large
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def distribute(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> {Nat.mul(Nat.mul(a,b),Nat.mul(c,d)) == Nat.mul(Nat.mul(a,c),Nat.mul(b,d)) : Nat}:
  +s = Nat.mul(b,Nat.mul(c,d))
  +t = Nat.mul(c,Nat.mul(b,d))
  +u = Nat.mul(Nat.mul(a,b),Nat.mul(c,d))
  +v = Nat.mul(Nat.mul(a,c),Nat.mul(b,d))
  Equal.trans(Nat,u,Nat.mul(a,s),v,N.mul_assoc(a,b,Nat.mul(c,d)),
    Equal.trans(Nat,Nat.mul(a,s),Nat.mul(a,t),v,Equal.cong(Nat,Nat,j => Nat.mul(a,j),s,t,Scale.factor(b,c,d)),
      Equal.sym(Nat,v,Nat.mul(a,t),N.mul_assoc(a,c,Nat.mul(b,d)))))

def left(+v: Nat,+k: Nat,+E: Nat,+D: Nat,+P: Nat,+g: Nat) ->
    {Nat.mul(Nat.mul(v,Nat.mul(k,Nat.mul(E,D))),Nat.mul(P,g)) == Nat.mul(Nat.mul(v,Nat.mul(E,P)),Nat.mul(Nat.mul(D,k),g)) : Nat}:
  +a = Nat.mul(k,Nat.mul(E,D))
  +b = Nat.mul(E,Nat.mul(k,D))
  +q = Nat.mul(P,g)
  +f = Nat.mul(E,P)
  +h = Nat.mul(Nat.mul(k,D),g)
  +r = Nat.mul(Nat.mul(D,k),g)
  +x = Nat.mul(Nat.mul(v,a),q)
  +y = Nat.mul(v,Nat.mul(a,q))
  +z = Nat.mul(v,Nat.mul(b,q))
  +out = Nat.mul(Nat.mul(v,f),r)
  Equal.trans(Nat,x,y,out,N.mul_assoc(v,a,q),
    Equal.trans(Nat,y,z,out,Equal.cong(Nat,Nat,j => Nat.mul(v,Nat.mul(j,q)),a,b,Scale.factor(k,E,D)),
      Equal.trans(Nat,z,Nat.mul(v,Nat.mul(f,h)),out,Equal.cong(Nat,Nat,j => Nat.mul(v,j),Nat.mul(b,q),Nat.mul(f,h),distribute(E,Nat.mul(k,D),P,g)),
        Equal.trans(Nat,Nat.mul(v,Nat.mul(f,h)),Nat.mul(v,Nat.mul(f,r)),out,
          Equal.cong(Nat,Nat,j => Nat.mul(v,Nat.mul(f,Nat.mul(j,g))),Nat.mul(k,D),Nat.mul(D,k),N.mul_comm(k,D)),
          Equal.sym(Nat,out,Nat.mul(v,Nat.mul(f,r)),N.mul_assoc(v,f,r))))))

def right(+v: Nat,+u: Nat,+S: Nat,+H: Nat,+K: Nat) ->
    {Nat.mul(Nat.mul(Nat.mul(v,u),S),Nat.mul(H,K)) == Nat.mul(Nat.mul(v,Nat.mul(K,S)),Nat.mul(H,u)) : Nat}:
  +a = Nat.mul(H,K)
  +b = Nat.mul(K,H)
  +c = Nat.mul(v,u)
  +p = Nat.mul(c,S)
  +r = Nat.mul(S,K)
  +s = Nat.mul(u,H)
  +t = Nat.mul(K,S)
  +w = Nat.mul(H,u)
  +out = Nat.mul(Nat.mul(v,t),w)
  Equal.trans(Nat,Nat.mul(p,a),Nat.mul(p,b),out,Equal.cong(Nat,Nat,j => Nat.mul(p,j),a,b,N.mul_comm(H,K)),
    Equal.trans(Nat,Nat.mul(p,b),Nat.mul(c,Nat.mul(S,b)),out,N.mul_assoc(c,S,b),
      Equal.trans(Nat,Nat.mul(c,Nat.mul(S,b)),Nat.mul(c,Nat.mul(r,H)),out,
        Equal.cong(Nat,Nat,j => Nat.mul(c,j),Nat.mul(S,b),Nat.mul(r,H),Equal.sym(Nat,Nat.mul(r,H),Nat.mul(S,b),N.mul_assoc(S,K,H))),
        Equal.trans(Nat,Nat.mul(c,Nat.mul(r,H)),Nat.mul(Nat.mul(v,r),s),out,distribute(v,u,r,H),
          Equal.trans(Nat,Nat.mul(Nat.mul(v,r),s),Nat.mul(Nat.mul(v,t),s),out,
            Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(v,j),s),r,t,N.mul_comm(S,K)),
            Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(v,t),j),s,w,N.mul_comm(u,H)))))))

def cross(+v: Nat,+steps: Nat,+D: Nat,+K: Nat,+i: Nat,+p: Nat,+q: Nat,+x: Nat,+y: Nat,+d: Nat,+C: Nat,
    d_eq: {d == Nat.mul(L.pow2(x),D) : Nat},C_eq: {C == Nat.mul(Nat.pow(10n,i),K) : Nat},
    bin: {Nat.mul(L.pow2(x),L.pow2(y)) == Nat.mul(K,L.pow2(q)) : Nat},
    +minus: Nat,decimal: {Nat.mul(Nat.mul(D,Nat.pow(10n,steps)),Nat.pow(10n,p)) == Nat.mul(Nat.pow(10n,i),Nat.pow(10n,minus)) : Nat}) ->
    {Nat.mul(Nat.mul(v,Nat.mul(Nat.pow(10n,steps),d)),Nat.mul(L.pow2(y),Nat.pow(10n,p))) ==
      Nat.mul(Nat.mul(Nat.mul(v,Nat.pow(10n,minus)),L.pow2(q)),C) : Nat}:
  +E = L.pow2(x)
  +P = L.pow2(y)
  +S = L.pow2(q)
  +g = Nat.pow(10n,p)
  +k = Nat.pow(10n,steps)
  +h = Nat.pow(10n,i)
  +u = Nat.pow(10n,minus)
  +a = Nat.mul(Nat.mul(v,Nat.mul(k,d)),Nat.mul(P,g))
  +b = Nat.mul(Nat.mul(v,Nat.mul(k,Nat.mul(E,D))),Nat.mul(P,g))
  +c = Nat.mul(Nat.mul(v,Nat.mul(E,P)),Nat.mul(Nat.mul(D,k),g))
  +z = Nat.mul(Nat.mul(v,Nat.mul(K,S)),Nat.mul(h,u))
  +rhs = Nat.mul(Nat.mul(Nat.mul(v,u),S),C)
  +fold = Equal.trans(Nat,rhs,Nat.mul(Nat.mul(Nat.mul(v,u),S),Nat.mul(h,K)),z,
    Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(Nat.mul(v,u),S),j),C,Nat.mul(h,K),C_eq),right(v,u,S,h,K))
  Equal.trans(Nat,a,b,rhs,Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(v,Nat.mul(k,j)),Nat.mul(P,g)),d,Nat.mul(E,D),d_eq),
    Equal.trans(Nat,b,c,rhs,left(v,k,E,D,P,g),Equal.trans(Nat,c,z,rhs,
      Equal.trans(Nat,c,Nat.mul(Nat.mul(v,Nat.mul(K,S)),Nat.mul(Nat.mul(D,k),g)),z,
        Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(v,j),Nat.mul(Nat.mul(D,k),g)),Nat.mul(E,P),Nat.mul(K,S),bin),
        Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(v,Nat.mul(K,S)),j),Nat.mul(Nat.mul(D,k),g),Nat.mul(h,u),decimal)),Equal.sym(Nat,rhs,z,fold))))

def model(+m: Nat,+delta: Nat,+p: Nat,+q: Nat) -> Sc.Ratio:
  +unit = L.pow2(p)
  Sc.Ratio{Nat.mul(m,unit),L.pow2(q),Nat.mul(2n,unit),Nat.mul(delta,unit)}

def columns(+v: Nat,+n: Nat,+p: Nat,+b: Nat,+f: Nat,eq: {Nat.add(v,n) == b : Nat}) ->
    {Nat.add(Nat.mul(v,Nat.mul(p,f)),Nat.mul(Nat.mul(n,p),f)) == Nat.mul(Nat.mul(b,p),f) : Nat}:
  +x = Nat.mul(v,Nat.mul(p,f))
  +y = Nat.mul(n,Nat.mul(p,f))
  +z = Nat.mul(b,Nat.mul(p,f))
  +u = Nat.mul(Nat.mul(n,p),f)
  +t = Nat.mul(Nat.mul(b,p),f)
  Equal.trans(Nat,Nat.add(x,u),Nat.add(x,y),t,Equal.cong(Nat,Nat,j => Nat.add(x,j),u,y,N.mul_assoc(n,p,f)),
    Equal.trans(Nat,Nat.add(x,y),z,t,Geometry.sum_mul(v,n,Nat.mul(p,f),b,eq),Equal.sym(Nat,t,z,N.mul_assoc(b,p,f))))

def upper_column(+u: Nat,+m: Nat,+p: Nat,+f: Nat,eq: {Nat.add(m,2n) == u : Nat}) ->
    {Nat.mul(u,Nat.mul(p,f)) == Nat.add(Nat.mul(Nat.mul(m,p),f),Nat.mul(Nat.mul(2n,p),f)) : Nat}:
  +x = Nat.mul(m,Nat.mul(p,f))
  +t = Nat.mul(Nat.mul(m,p),f)
  +y = Nat.mul(Nat.mul(2n,p),f)
  +z = Nat.mul(u,Nat.mul(p,f))
  Equal.trans(Nat,z,Nat.add(x,y),Nat.add(t,y),Equal.sym(Nat,Nat.add(x,y),z,
    Equal.trans(Nat,Nat.add(x,y),Nat.mul(Nat.mul(u,p),f),z,columns(m,2n,p,u,f,eq),N.mul_assoc(u,p,f))),
    Equal.cong(Nat,Nat,j => Nat.add(j,y),x,t,Equal.sym(Nat,t,x,N.mul_assoc(m,p,f))))

def member(+even: Bool,+l: Nat,+h: Nat,+m: Nat,+delta: Nat,+C: Nat,+d: Nat,+v: Nat,+p: Nat,+q: Nat,+src: Nat,+dst: Nat,
    C_pos: N.lt(0n,C),dst_pos: N.lt(0n,dst),lower: {Nat.add(l,delta) == m : Nat},upper: {Nat.add(m,2n) == h : Nat},
    cross: {Nat.mul(Nat.mul(v,d),Nat.mul(L.pow2(p),dst)) == Nat.mul(Nat.mul(src,L.pow2(q)),C) : Nat},
    inside: Sym.Symmetric(even,Nat.mul(l,C),Nat.mul(h,C),Nat.mul(v,d))) -> Mid.rational_at(even,model(m,delta,p,q),src,dst):
  +P = L.pow2(p)
  +S = L.pow2(q)
  +f = Nat.mul(P,dst)
  +r = Nat.mul(m,P)
  +lo = Nat.mul(l,f)
  +hi = Nat.mul(h,f)
  Rational.margins(even,r,S,Nat.mul(2n,P),Nat.mul(delta,P),lo,hi,src,dst,
    columns(l,delta,P,m,dst,lower),upper_column(h,m,P,dst,upper),
    Rational.transfer(even,l,h,Nat.mul(v,d),Nat.mul(src,S),C,f,C_pos,Large.product_positive(P,dst,Field.pow2_pos(p),dst_pos),cross,inside))
