import Base
import ./round-forward-cutoff-proof.bend as Cut
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-grid-transport-proof.bend as Move
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-reader-cutoff-index-proof.bend as Index
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def zero_rank(+n: Nat,+d: Nat,+p: Nat,cell: Cell.Cell(True{},0n,Nat.double(n),Nat.mul(L.pow2(p),d))) ->
    N.le(Nat.mul(n,2n),Nat.mul(Nat.mul(1n,L.pow2(p)),d)):
  (_,hi) = cell
  +v = L.pow2(p)
  Cast.le_left_at(Nat.mul(n,2n),Nat.double(n),Nat.mul(Nat.mul(1n,v),d),Move.two(n),
    Cast.le_right_at(Nat.double(n),Nat.mul(v,d),Nat.mul(Nat.mul(1n,v),d),
      Equal.cong(Nat,Nat,t => Nat.mul(t,d),v,Nat.mul(1n,v),Equal.sym(Nat,Nat.mul(1n,v),v,N.one_mul(v))),hi))

def zero_at(+n: Nat,+d: Nat,+C: Nat,+D: Nat,+p: Nat,+x: Nat,+v: Nat,+b: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),
    ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(b))) : Nat},
    exp: {Nat.add(Nat.add(p,x),v) == Nat.add(0n,Nat.add(1n,b)) : Nat},
    cell: Cell.Cell(True{},0n,Nat.double(n),Nat.mul(L.pow2(p),d))) -> N.le(Nat.mul(C,L.pow2(v)),D):
  Cast.le_right_at(Nat.mul(C,L.pow2(v)),Nat.mul(Nat.mul(1n,L.pow2(0n)),D),D,N.one_mul(D),
    Cut.zero(n,d,C,D,p,x,v,b,dp,Dp,ratio,exp,zero_rank(n,d,p,cell)))

def cutoff_rank(+n: Nat,+d: Nat,+m: Nat,+c: Nat,+p: Nat,coef: {1n+c == Nat.double(m) : Nat},
    cell: Cell.Cell(True{},m,Nat.double(n),Nat.mul(L.pow2(p),d))) -> N.le(Nat.mul(Nat.mul(c,L.pow2(p)),d),Nat.mul(n,2n)):
  (lo,_) = cell
  +D = Nat.mul(L.pow2(p),d)
  +x = Nat.mul(c,D)
  +z = Nat.double(n)
  +center = Cell.center(m,D)
  +one = Equal.trans(Nat,Nat.add(x,D),Nat.mul(1n+c,D),Nat.mul(Nat.double(m),D),
    Equal.sym(Nat,Nat.mul(1n+c,D),Nat.add(x,D),N.succ_mul(c,D)),Equal.cong(Nat,Nat,t => Nat.mul(t,D),1n+c,Nat.double(m),coef))
  +two = Equal.trans(Nat,Nat.mul(Nat.double(m),D),Nat.double(Nat.mul(m,D)),center,
    Equal.sym(Nat,Nat.double(Nat.mul(m,D)),Nat.mul(Nat.double(m),D),N.double_mul(m,D)),
    Equal.sym(Nat,center,Nat.double(Nat.mul(m,D)),Grid.doubled(m,D)))
  +le = Index.cancel(x,z,D,Cast.le_left_at(Nat.add(x,D),center,Nat.add(z,D),Equal.trans(Nat,Nat.add(x,D),Nat.mul(Nat.double(m),D),center,one,two),lo))
  Cast.le_left_at(Nat.mul(Nat.mul(c,L.pow2(p)),d),x,Nat.mul(n,2n),N.mul_assoc(c,L.pow2(p),d),
    Cast.le_right_at(x,z,Nat.mul(n,2n),Equal.sym(Nat,Nat.mul(n,2n),z,Move.two(n)),le))

def overflow_at(+n: Nat,+d: Nat,+C: Nat,+D: Nat,+m: Nat,+c: Nat,+p: Nat,+x: Nat,+u: Nat,+b: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),coef: {1n+c == Nat.double(m) : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(b))) : Nat},
    exp: {Nat.add(Nat.add(p,x),0n) == Nat.add(u,Nat.add(1n,b)) : Nat},
    cell: Cell.Cell(True{},m,Nat.double(n),Nat.mul(L.pow2(p),d))) -> N.le(Nat.mul(Nat.mul(c,L.pow2(u)),D),C):
  Cast.le_right_at(Nat.mul(Nat.mul(c,L.pow2(u)),D),Nat.mul(C,L.pow2(0n)),C,N.mul_one(C),
    Cut.overflow(n,d,C,D,c,p,x,u,1n,b,dp,Dp,ratio,exp,cutoff_rank(n,d,m,c,p,coef,cell)))
