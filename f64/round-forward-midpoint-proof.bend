import Base
import ./decimal-reader-grid-transport-proof.bend as Grid
import ./decimal-reader-midpoint-transport-proof.bend as Move
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-neighbors-proof.bend as Near
import ./decimal-print-interval-proof.bend as End
import ./decimal-reader-grid-proof.bend as G
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-reader-seed-proof.bend as Seed
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-cache-product-interval-proof.bend as Cast
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def aligned(+even: Bool,+m: Nat,+width: Nat,+half: Nat,+p: Nat,+q: Nat,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+bias: Nat,+h: Nat,+step: Nat,
    +f_pos: N.lt(0n,Nat.mul(d,bias)),+g_pos: N.lt(0n,Nat.mul(Nat.mul(h,D),q)),
    value: {Nat.mul(C,Nat.mul(d,bias)) == Nat.mul(n,Nat.mul(h,D)) : Nat},
    powers: {Nat.mul(p,bias) == Nat.mul(step,Nat.mul(h,q)) : Nat},
    cell: Move.Margins(even,Nat.mul(Nat.mul(m,width),Nat.mul(step,d)),Nat.mul(n,2n),Nat.mul(step,d),Nat.mul(half,Nat.mul(step,d)))) ->
    Near.Contains(even,Nat.mul(Nat.mul(m,width),Nat.mul(p,D)),Nat.mul(2n,q),Nat.mul(p,D),Nat.mul(half,Nat.mul(p,D)),C):
  (lo,hi) = cell
  +a = Nat.mul(p,D)
  +b = Nat.mul(step,d)
  +f = Nat.mul(d,bias)
  +g = Nat.mul(Nat.mul(h,D),q)
  +c = Nat.mul(m,width)
  +x = Nat.mul(n,2n)
  +y = Nat.mul(C,Nat.mul(2n,q))
  +z = Nat.mul(c,b)
  +w = Nat.mul(c,a)
  +eq = Grid.margin_eq(p,D,d,bias,h,q,step,powers)
  +center = Equal.sym(Nat,Nat.mul(w,f),Nat.mul(z,g),Grid.common_margin(a,b,f,g,c,eq))
  +point = Equal.sym(Nat,Nat.mul(y,f),Nat.mul(x,g),Grid.point_eq(C,n,2n,q,f,Nat.mul(h,D),value))
  +left = Equal.sym(Nat,Nat.mul(a,f),Nat.mul(b,g),eq)
  +right = Equal.sym(Nat,Nat.mul(Nat.mul(half,a),f),Nat.mul(Nat.mul(half,b),g),Grid.common_margin(a,b,f,g,half,eq))
  (Move.transport_le(even,z,x,b,w,y,a,g,f,g_pos,f_pos,center,point,left,lo),
    Move.transport_le(even,x,z,Nat.mul(half,b),y,w,Nat.mul(half,a),g,f,g_pos,f_pos,point,center,right,hi))

def from_cell(+even: Bool,+m: Nat,+n: Nat,+d: Nat,proof: Cell.Cell(even,m,Nat.double(n),d)) ->
    Move.Margins(even,Nat.mul(Nat.mul(m,2n),d),Nat.mul(n,2n),d,Nat.mul(1n,d)):
  (lo,hi) = proof
  %Equal.sym(Nat,Nat.mul(Nat.mul(m,2n),d),Cell.center(m,d),Grid.center(m,d)) : Move.Margins(even,_,Nat.mul(n,2n),d,Nat.mul(1n,d))
  %Equal.sym(Nat,Nat.mul(n,2n),Nat.double(n),Grid.two(n)) : Move.Margins(even,Cell.center(m,d),_,d,Nat.mul(1n,d))
  %Equal.sym(Nat,Nat.mul(1n,d),d,N.one_mul(d)) : Move.Margins(even,Cell.center(m,d),Nat.double(n),d,_)
  (lo,hi)

def regular(+even: Bool,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+bound: Nat,+x: Nat,+k: Nat,+n: Nat,+d: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),eq: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bound))) : Nat},
    powers: {Nat.add(a,bound) == Nat.add(k,Nat.add(x,q)) : Nat},
    cell: Cell.Cell(even,m,Nat.double(n),Band.edge(d,k))) ->
    Near.Contains(even,Nat.mul(Nat.mul(m,2n),Band.edge(D,a)),Nat.mul(2n,L.pow2(q)),Band.edge(D,a),Nat.mul(1n,Band.edge(D,a)),C):
  +A = L.pow2(a)
  +Q = L.pow2(q)
  +X = L.pow2(x)
  +P = L.pow2(bound)
  +K = L.pow2(k)
  +f = Nat.mul(d,P)
  +hd = Nat.mul(X,D)
  +src = Nat.mul(Nat.mul(n,X),D)
  +dst = Nat.mul(C,f)
  +cross = Equal.trans(Nat,dst,src,Nat.mul(n,hd),Equal.sym(Nat,src,dst,eq),N.mul_assoc(n,X,D))
  aligned(even,m,2n,1n,A,Q,C,D,n,d,P,X,K,
    G.mul_pos(d,P,dp,Field.pow2_pos(bound)),G.mul_pos(hd,Q,G.mul_pos(X,D,Field.pow2_pos(x),Dp),Field.pow2_pos(q)),
    cross,Grid.powered(a,bound,k,x,q,powers),from_cell(even,m,n,Band.edge(d,k),cell))

def twice_ge(+d: Nat) -> N.le(d,Nat.double(d)):
  %N.double_eq_add_sym(d) : N.le(d,_)
  N.le_add_right(d,d)

def rebased(+m: Nat,+a: Nat,+d: Nat,span: {Nat.double(m) == a : Nat}) -> {Cell.center(m,Nat.mul(2n,d)) == Cell.center(a,d) : Nat}:
  +b = Nat.double(d)
  +dd = Nat.add(d,d)
  +b2 = Nat.add(b,b)
  +step = Nat.mul(m,b2)
  +z = Nat.double(Nat.mul(m,dd))
  +y = Nat.mul(Nat.double(m),dd)
  +u = Nat.mul(m,Nat.double(dd))
  +rewrite = Equal.cong(Nat,Nat,t => Cell.center(m,t),Nat.mul(2n,d),b,Grid.left_two(d))
  +mo = Equal.cong(Nat,Nat,t => Nat.mul(m,t),b2,Nat.double(dd),Equal.sym(Nat,Nat.double(dd),b2,N.double_add(d,d)))
  +half = Equal.trans(Nat,step,u,z,mo,N.mul_double(m,dd))
  +full = Equal.trans(Nat,z,y,Cell.center(a,d),N.double_mul(m,dd),Equal.cong(Nat,Nat,t => Nat.mul(t,dd),Nat.double(m),a,span))
  Equal.trans(Nat,Cell.center(m,Nat.mul(2n,d)),step,Cell.center(a,d),rewrite,Equal.trans(Nat,step,z,Cell.center(a,d),half,full))

def carried(+m: Nat,+a: Nat,+n: Nat,+d: Nat,span: {Nat.double(m) == a : Nat},
    cell: Cell.Cell(True{},a,Nat.double(n),d)) ->
    Move.Margins(True{},Nat.mul(Nat.mul(m,4n),d),Nat.mul(n,2n),d,Nat.mul(2n,d)):
  (lo,hi) = cell
  +x = Nat.double(n)
  +c = Cell.center(a,d)
  +b = Nat.double(d)
  +end = Nat.mul(Nat.mul(m,4n),d)
  +same = Equal.trans(Nat,end,Cell.center(m,b),c,Grid.fine_center(m,d),
    Equal.trans(Nat,Cell.center(m,b),Cell.center(m,Nat.mul(2n,d)),c,
      Equal.cong(Nat,Nat,t => Cell.center(m,t),b,Nat.mul(2n,d),Equal.sym(Nat,Nat.mul(2n,d),b,Grid.left_two(d))),
      rebased(m,a,d,span)))
  +left = Cast.le_left_at(end,c,Nat.add(x,d),same,lo)
  +right = N.le_trans(x,Nat.add(c,d),Nat.add(c,b),hi,N.add_le_add_left(d,b,c,twice_ge(d)))
  ((%Equal.sym(Nat,Nat.mul(n,2n),x,Grid.two(n)) : N.le(end,Nat.add(_,d)); left),
    (%Equal.sym(Nat,Nat.mul(n,2n),x,Grid.two(n)) : N.le(_,Nat.add(end,Nat.mul(2n,d)))
     %Equal.sym(Nat,end,c,same) : N.le(x,Nat.add(_,Nat.mul(2n,d)))
     %Equal.sym(Nat,Nat.mul(2n,d),b,Grid.left_two(d)) : N.le(x,Nat.add(c,_))
     right))
