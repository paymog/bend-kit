import Base
import ./decimal-neighbors-proof.bend as Near
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-reader-midpoint-band-proof.bend as Scale
import ./decimal-reader-grid-transport-proof.bend as Transport
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Point(+C: Nat,+q: Nat) -> Nat:
  Nat.mul(C,Nat.mul(2n,L.pow2(q)))

def Center(+m: Nat,+D: Nat,+a: Nat) -> Nat:
  Nat.mul(Nat.mul(m,4n),Band.edge(D,a))

def Asymmetric(+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat) -> Type:
  Near.Contains(True{},Center(m,D,a),Nat.mul(2n,L.pow2(q)),Band.edge(D,a),Nat.mul(2n,Band.edge(D,a)),C)

def fine_center(+m: Nat,+p: Nat) -> {Nat.mul(Nat.mul(Nat.double(m),2n),p) == Nat.mul(Nat.mul(m,4n),p) : Nat}:
  +a = Nat.double(m)
  +b = Nat.mul(m,2n)
  +c = Nat.mul(Nat.mul(a,2n),p)
  +d = Nat.mul(Nat.mul(b,2n),p)
  +v = Nat.mul(Nat.mul(m,4n),p)
  Equal.trans(Nat,c,d,v,Equal.cong(Nat,Nat,x => Nat.mul(Nat.mul(x,2n),p),a,b,Equal.sym(Nat,b,a,Transport.two(m))),
    Equal.cong(Nat,Nat,x => Nat.mul(x,p),Nat.mul(b,2n),Nat.mul(m,4n),N.mul_assoc(m,2n,2n)))

def coarse_center(+m: Nat,+p: Nat,+r: Nat,step: {r == Nat.mul(2n,p) : Nat}) ->
    {Nat.mul(Nat.mul(m,2n),r) == Nat.mul(Nat.mul(m,4n),p) : Nat}:
  +w = Nat.mul(m,2n)
  +u = Nat.mul(w,Nat.mul(2n,p))
  +v = Nat.mul(Nat.mul(w,2n),p)
  +z = Nat.mul(Nat.mul(m,4n),p)
  Equal.trans(Nat,Nat.mul(w,r),u,z,Equal.cong(Nat,Nat,x => Nat.mul(w,x),r,Nat.mul(2n,p),step),
    Equal.trans(Nat,u,v,z,Equal.sym(Nat,v,u,N.mul_assoc(w,2n,p)),
      Equal.cong(Nat,Nat,x => Nat.mul(x,p),Nat.mul(w,2n),Nat.mul(m,4n),N.mul_assoc(m,2n,2n))))

def wide_step(+D: Nat,+a: Nat) -> {Band.edge(D,1n+a) == Nat.mul(2n,Band.edge(D,a)) : Nat}:
  +p = Band.edge(D,a)
  Equal.trans(Nat,Band.edge(D,1n+a),Nat.double(p),Nat.mul(2n,p),Scale.next_stride(D,a),Equal.sym(Nat,Nat.mul(2n,p),Nat.double(p),Transport.left_two(p)))

def fine(+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,side: N.lt(Point(C,q),Center(m,D,a)),inside: Asymmetric(m,C,D,a,q)) ->
    Mid.NormalCell(True{},Nat.double(m),C,D,a,q):
  (lo,hi) = inside
  +x = Point(C,q)
  +p = Band.edge(D,a)
  +c = Center(m,D,a)
  +from = Nat.mul(Nat.mul(Nat.double(m),2n),p)
  +same = Equal.sym(Nat,from,c,fine_center(m,p))
  (%same : N.le(_,Nat.add(x,p)); lo,
   (%same : N.le(x,Nat.add(_,Nat.mul(1n,p))); %Equal.sym(Nat,Nat.mul(1n,p),p,N.one_mul(p)) : N.le(x,Nat.add(c,_));
    N.le_trans(x,c,Nat.add(c,p),N.le_of_lt(x,c,side),N.le_add_right(c,p))))

def coarse(+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,side: N.le(Center(m,D,a),Point(C,q)),inside: Asymmetric(m,C,D,a,q)) ->
    Mid.NormalCell(True{},m,C,D,1n+a,q):
  (lo,hi) = inside
  +x = Point(C,q)
  +p = Band.edge(D,a)
  +r = Band.edge(D,1n+a)
  +c = Center(m,D,a)
  +from = Nat.mul(Nat.mul(m,2n),r)
  +step = wide_step(D,a)
  +same = Equal.sym(Nat,from,c,coarse_center(m,p,r,step))
  (%same : N.le(_,Nat.add(x,r)); N.le_trans(c,x,Nat.add(x,r),side,N.le_add_right(x,r)),
   (%same : N.le(x,Nat.add(_,Nat.mul(1n,r))); %Equal.sym(Nat,Nat.mul(1n,r),r,N.one_mul(r)) : N.le(x,Nat.add(c,_)); %Equal.sym(Nat,r,Nat.mul(2n,p),step) : N.le(x,Nat.add(c,_)); hi))
