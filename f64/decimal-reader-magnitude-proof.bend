import Base
import ./decimal-reader-binade-proof.bend as B
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-cutoff-index-proof.bend as Index
import ./decimal-cache-narrow-proof.bend as Order
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def edge_product(+d: Nat,+a: Nat,+b: Nat) ->
    {B.edge(d,Nat.add(a,b)) == Nat.mul(B.edge(d,b),L.pow2(a)) : Nat}:
  Equal.trans(Nat,B.edge(d,Nat.add(a,b)),B.edge(d,Nat.add(b,a)),Nat.mul(B.edge(d,b),L.pow2(a)),
    Equal.cong(Nat,Nat,k => B.edge(d,k),Nat.add(a,b),Nat.add(b,a),N.add_comm(a,b)),B.shift_edge(d,b,a))

def point(+C: Nat,+q: Nat) -> {Nat.double(Nat.mul(C,L.pow2(q))) == B.edge(C,1n+q) : Nat}:
  +p = L.pow2(q)
  Equal.trans(Nat,Nat.double(Nat.mul(C,p)),Nat.double(Nat.mul(p,C)),B.edge(C,1n+q),
    Equal.cong(Nat,Nat,Nat.double,Nat.mul(C,p),Nat.mul(p,C),N.mul_comm(C,p)),N.double_mul(p,C))

def at_least(+even: Bool,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,nonzero: N.le(1n,m),
    inside: Cell.Cell(even,m,Nat.double(Nat.mul(C,L.pow2(q))),B.edge(D,a))) -> N.le(B.edge(D,a),B.edge(C,1n+q)):
  (lo,hi) = inside
  +edge = B.edge(D,a)
  +two = Nat.add(edge,edge)
  +t = Nat.double(Nat.mul(C,L.pow2(q)))
  +c = Cell.center(m,edge)
  +left : N.le(two,c) = (%N.one_mul(two) : N.le(_,c); N.mul_le_mul_right(1n,m,two,nonzero))
  %point(C,q) : N.le(edge,_)
  Index.cancel(edge,t,edge,N.le_trans(two,c,Nat.add(t,edge),left,Cell.weak(even,c,Nat.add(t,edge),lo)))

def minimum(+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,+bias: Nat,above: N.le(1n,be),
    index: {Nat.add(a,bias) == Nat.add(be,q) : Nat},lo: N.le(B.edge(D,a),B.edge(C,1n+q))) -> N.le(D,Nat.mul(C,L.pow2(bias))):
  +k : Nat = 1n+q
  +p = L.pow2(k)
  +mid = B.edge(D,Nat.add(a,bias))
  +hi = B.edge(C,Nat.add(bias,k))
  +lower : N.le(B.edge(D,k),mid) = (%Equal.sym(Nat,Nat.add(a,bias),Nat.add(be,q),index) : N.le(B.edge(D,k),B.edge(D,_));
    B.edge_order(D,k,Nat.add(be,q),N.add_le_add_right(1n,be,q,above)))
  +upper : N.le(mid,hi) = (
    %Equal.sym(Nat,mid,Nat.mul(B.edge(D,a),L.pow2(bias)),B.shift_edge(D,a,bias)) : N.le(_,hi);
    %Equal.sym(Nat,hi,Nat.mul(B.edge(C,k),L.pow2(bias)),edge_product(C,bias,k)) : N.le(Nat.mul(B.edge(D,a),L.pow2(bias)),_);
    N.mul_le_mul_right(B.edge(D,a),B.edge(C,k),L.pow2(bias),lo))
  +out = Nat.mul(C,L.pow2(bias))
  +eq = Equal.trans(Nat,hi,B.edge(C,Nat.add(k,bias)),Nat.mul(out,p),
    Equal.cong(Nat,Nat,j => B.edge(C,j),Nat.add(bias,k),Nat.add(k,bias),N.add_comm(bias,k)),
    Equal.trans(Nat,B.edge(C,Nat.add(k,bias)),Nat.mul(B.edge(C,bias),p),Nat.mul(out,p),edge_product(C,k,bias),
      Equal.cong(Nat,Nat,j => Nat.mul(j,p),B.edge(C,bias),out,N.mul_comm(L.pow2(bias),C))))
  Order.cancel_le(D,out,p,Field.pow2_pos(k),(%N.mul_comm(p,D) : N.le(_,Nat.mul(out,p)); %eq : N.le(B.edge(D,k),_); N.le_trans(B.edge(D,k),mid,hi,lower,upper)))

def maximum(+C: Nat,+D: Nat,+a: Nat,+q: Nat,+n: Nat,+max: Nat,
    extent: N.le(Nat.add(n,a),Nat.add(max,q)),hi: N.lt(Nat.mul(C,L.pow2(q)),B.edge(D,Nat.add(n,a)))) -> N.lt(C,Nat.mul(D,L.pow2(max))):
  +p = L.pow2(q)
  +z = Nat.mul(D,L.pow2(max))
  +limit = B.edge(D,Nat.add(max,q))
  +eq = Equal.trans(Nat,limit,Nat.mul(B.edge(D,max),p),Nat.mul(z,p),B.shift_edge(D,max,q),
    Equal.cong(Nat,Nat,j => Nat.mul(j,p),B.edge(D,max),z,N.mul_comm(L.pow2(max),D)))
  N.lt_of_mul_lt_mul_right(C,z,p,(%eq : N.lt(Nat.mul(C,p),_);
    N.lt_of_lt_of_le(Nat.mul(C,p),B.edge(D,Nat.add(n,a)),limit,hi,B.edge_order(D,Nat.add(n,a),Nat.add(max,q),extent))))
