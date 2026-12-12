import Base
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-midpoint-transport-proof.bend as Move
import ./decimal-reader-grid-transport-proof.bend as Grid
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-midpoint-transfer-proof.bend as Sum
import bend-mathlib@0.8.0.0/nat.bend as N

def exact(+m: Nat,+n: Nat,+d: Nat,
    up: N.le(Cell.center(m,Nat.double(d)),Nat.double(n)),
    cell: Cell.Cell(True{},m,Nat.double(n),Nat.double(d))) ->
    Move.Margins(True{},Nat.mul(Nat.mul(m,4n),d),Nat.mul(n,2n),d,Nat.mul(2n,d)):
  (_,hi) = cell
  +x = Nat.double(n)
  +w = Nat.mul(n,2n)
  +c = Cell.center(m,Nat.double(d))
  +a = Nat.mul(Nat.mul(m,4n),d)
  +s = Nat.mul(2n,d)
  +t = Nat.double(d)
  +le = N.le_trans(c,x,Nat.add(x,d),up,N.le_add_right(x,d))
  +center = Grid.fine_center(m,d)
  +point = Grid.two(n)
  +span = Grid.left_two(d)
  (Cast.le_left_at(a,c,Nat.add(w,d),center,
      Cast.le_right_at(c,Nat.add(x,d),Nat.add(w,d),Equal.cong(Nat,Nat,k => Nat.add(k,d),x,w,Equal.sym(Nat,w,x,point)),le)),
    Cast.le_left_at(w,x,Nat.add(a,s),point,
      Cast.le_right_at(x,Nat.add(c,t),Nat.add(a,s),Sum.sum_cong(c,t,a,s,Equal.sym(Nat,a,c,center),Equal.sym(Nat,s,t,span)),hi)))
