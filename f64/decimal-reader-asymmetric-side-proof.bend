import Base
import ./decimal-reader-asymmetric-grid-proof.bend as A
import ./decimal-reader-native-binade-proof.bend as Physical
import ./decimal-reader-binade-proof.bend as B
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-grid-transport-proof.bend as Trans
import ./decimal-reader-midpoint-band-proof.bend as M
import ./decimal-reader-midpoint-transport-proof.bend as Move
import ./decimal-limb-proof.bend as Big
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def point(+C: Nat,+q: Nat) -> {A.Point(C,q) == Nat.double(Nat.mul(C,L.pow2(q))) : Nat}:
  +p = L.pow2(q)
  +x = Nat.mul(C,p)
  Equal.trans(Nat,A.Point(C,q),Nat.mul(x,2n),Nat.double(x),
    Equal.trans(Nat,A.Point(C,q),Nat.mul(Nat.mul(C,2n),p),Nat.mul(x,2n),
      Equal.sym(Nat,Nat.mul(Nat.mul(C,2n),p),A.Point(C,q),N.mul_assoc(C,2n,p)),Big.product_order(C,2n,p)),Trans.two(x))

def center(+D: Nat,+a: Nat,+h: Nat) -> {A.Center(L.pow2(h),D,a) == Cell.center(L.pow2(h),B.edge(D,1n+a)) : Nat}:
  +m = L.pow2(h)
  +d = B.edge(D,a)
  Equal.trans(Nat,A.Center(m,D,a),Cell.center(m,Nat.double(d)),Cell.center(m,B.edge(D,1n+a)),
    Trans.fine_center(m,d),Equal.cong(Nat,Nat,j => Cell.center(m,j),Nat.double(d),B.edge(D,1n+a),Equal.sym(Nat,B.edge(D,1n+a),Nat.double(d),M.next_stride(D,a))))

def side(+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: Nat) ->
    {Nat.is_lt(A.Point(C,q),A.Center(L.pow2(h),D,a)) == Physical.midpoint_guard(Nat.mul(C,L.pow2(q)),D,a,h) : Bool}:
  +n = Nat.double(Nat.mul(C,L.pow2(q)))
  +x = A.Point(C,q)
  +y = A.Center(L.pow2(h),D,a)
  +z = Cell.center(L.pow2(h),B.edge(D,1n+a))
  Equal.trans(Bool,Nat.is_lt(x,y),Nat.is_lt(n,y),Nat.is_lt(n,z),
    Equal.cong(Nat,Bool,p => Nat.is_lt(p,y),x,n,point(C,q)),Equal.cong(Nat,Bool,p => Nat.is_lt(n,p),y,z,center(D,a,h)))

type Chosen<-C: Nat,-D: Nat,-a: Nat,-q: Nat,-h: Nat> is Type:
  Previous{side: N.lt(A.Point(C,q),A.Center(L.pow2(h),D,a)),band: B.Band<Nat.mul(C,L.pow2(q)),D,Nat.add(h,a)>}
  Current{side: N.le(A.Center(L.pow2(h),D,a),A.Point(C,q)),band: B.Band<Nat.mul(C,L.pow2(q)),D,Nat.add(h,1n+a)>}

def at(b: Bool,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: Nat,
    check: {Nat.is_lt(A.Point(C,q),A.Center(L.pow2(h),D,a)) == b : Bool},
    band: B.Band<Nat.mul(C,L.pow2(q)),D,Bool.pick(Nat,b,Nat.add(h,a),Nat.add(h,1n+a))>) -> Chosen<C,D,a,q,h>:
  match b:
    case True{}: Previous{check,band}
    case False{}: Current{N.le_of_not_lt(A.Point(C,q),A.Center(L.pow2(h),D,a),check),band}

def exact(+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: Nat,dp: N.lt(0n,D),inside: A.Asymmetric(L.pow2(h),C,D,a,q)) ->
    Chosen<C,D,a,q,h>:
  +x = Nat.mul(C,L.pow2(q))
  +g = Nat.is_lt(A.Point(C,q),A.Center(L.pow2(h),D,a))
  +p = Physical.midpoint_guard(x,D,a,h)
  +u = B.edge(D,a)
  +v = A.Center(L.pow2(h),D,a)
  raw : Move.Margins(True{},v,Nat.mul(x,2n),u,Nat.mul(2n,u)) = Physical.point_sigma(True{},4n,2n,L.pow2(h),C,D,a,q,inside)
  at(g,C,D,a,q,h,{==},(%Equal.sym(Bool,g,p,side(C,D,a,q,h)) : B.Band<x,D,Bool.pick(Nat,_,Nat.add(h,a),Nat.add(h,1n+a))>;
    Physical.asymmetric(x,D,a,h,dp,raw)))
