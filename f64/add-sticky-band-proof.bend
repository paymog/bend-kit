import Base
import ./add-aligned-proof.bend as A
import ./add-aligned-residue-proof.bend as R
import ./decimal-alignment-proof.bend as Ratio
import ./add-dyadic-proof.bend as D
import ./decimal-reader-cutoff-index-proof.bend as Order
import ./decimal-cache-product-interval-proof.bend as Cast
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lower_target(same: Bool,+a: Nat,+b: Nat,+n: Nat,+v: Nat,+lo: N.le(Nat.add(n,v),a),+small: N.le(b,v)) ->
    N.le(n,D.combine(same,a,b)):
  match same:
    case True{}:
      N.le_trans(n,Nat.add(n,v),Nat.add(a,b),N.le_add_right(n,v),N.le_trans(Nat.add(n,v),a,Nat.add(a,b),lo,N.le_add_right(a,b)))
    case False{}:
      +fit = N.le_trans(b,v,a,small,N.le_trans(v,Nat.add(n,v),a,N.le_add_left(v,n),lo))
      +m = Nat.sub(a,b)
      +le : N.le(Nat.add(n,b),a) = N.le_trans(Nat.add(n,b),Nat.add(n,v),a,N.add_le_add_left(b,v,n,small),lo)
      Order.cancel(n,m,b,Cast.le_right_at(Nat.add(n,b),a,Nat.add(m,b),Equal.sym(Nat,Nat.add(m,b),a,N.sub_add_cancel(a,b,fit)),le))

def retarget(same: Bool,+a: Nat,+b: Nat,+d: Nat,+c: Nat,proof: N.le(c,D.combine(same,Nat.mul(a,d),b))) -> N.le(c,A.target(same,a,b,d)):
  match same:
    case True{}: proof
    case False{}: proof

def lower_once(+same: Bool,+a: Nat,+b: Nat,+d: Nat,+m: Nat,+cut: Nat,
    low: N.le(Nat.add(cut,m),a),small: N.le(b,Nat.mul(m,d))) -> N.le(Nat.mul(cut,d),A.target(same,a,b,d)):
  +n = Nat.mul(cut,d)
  +v = Nat.mul(m,d)
  +u = Nat.mul(a,d)
  +sum : N.le(Nat.add(n,v),u) = (%Equal.sym(Nat,Nat.add(n,v),Nat.mul(Nat.add(cut,m),d),Equal.sym(Nat,Nat.mul(Nat.add(cut,m),d),Nat.add(n,v),N.add_mul(cut,m,d))) : N.le(_,u);
    N.mul_le_mul_right(Nat.add(cut,m),a,d,low))
  retarget(same,a,b,d,n,lower_target(same,u,b,n,v,sum,small))

def dominates(+m: Nat,+b: Nat,+scale: Nat,+d: Nat,rank: {Nat.mul(m,scale) == b : Nat},grows: N.le(scale,d)) -> N.le(b,Nat.mul(m,d)):
  %rank : N.le(_,Nat.mul(m,d))
  N.mul_le_mul_left(scale,d,m,grows)

def lower_rank(+same: Bool,+a: Nat,+b: Nat,+q: Nat,+r: Nat,+m: Nat,+scale: Nat,+cut: Nat,+k: Nat,
    power: {L.pow2(64n) == scale : Nat},packed: {Nat.mul(m,scale) == b : Nat},wide: N.lt(64n,k),
    enough: N.le(Nat.add(cut,m),a),fit: N.lt(r,L.pow2(k)),exact: {R.source(q,L.pow2(k),r) == A.target(same,a,b,L.pow2(k)) : Nat}) -> N.le(cut,q):
  +d = L.pow2(k)
  +small = dominates(m,b,scale,d,packed,(%power : N.le(_,d); N.le_of_lt(L.pow2(64n),d,Field.pow2_lt(64n,k,wide))))
  Ratio.lower_quotient(Nat.is_lt(q,cut),q,r,A.target(same,a,b,d),d,cut,{==},lower_once(same,a,b,d,m,cut,enough,small),fit,exact)
