import Base
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-print-interval-proof.bend as End
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-fast-floor-proof.bend as Strict
import ./round-remainder-proof.bend as Rem
import bend-mathlib@0.8.0.0/nat.bend as N

def center(+m: Nat,+b: Nat,+d: Nat) -> {Cell.center(m,Nat.mul(b,d)) == Nat.double(Nat.mul(Nat.mul(m,b),d)) : Nat}:
  +x = Nat.mul(m,Nat.mul(b,d))
  +y = Nat.mul(Nat.mul(m,b),d)
  Equal.trans(Nat,Cell.center(m,Nat.mul(b,d)),Nat.double(x),Nat.double(y),Grid.doubled(m,Nat.mul(b,d)),
    Equal.cong(Nat,Nat,Nat.double,x,y,Equal.sym(Nat,y,x,N.mul_assoc(m,b,d))))

def lower_center(+q: Nat,+b: Nat,+d: Nat,+n: Nat,+r: Nat,+k: Nat,
    edge: {Nat.mul(q,b) == k : Nat},low: N.le(k,n)) -> N.le(Cell.center(q,Nat.mul(b,d)),Nat.double(Nat.add(Nat.mul(n,d),r))):
  +p = Nat.mul(n,d)
  +x = Nat.mul(Nat.mul(q,b),d)
  +y = Nat.add(p,r)
  +h = Cast.le_left_at(Nat.mul(q,b),k,n,edge,low)
  +qle = N.le_trans(x,p,y,N.mul_le_mul_right(Nat.mul(q,b),n,d,h),N.le_add_right(p,r))
  Cast.le_left_at(Cell.center(q,Nat.mul(b,d)),Nat.double(x),Nat.double(y),center(q,b,d),N.double_le_double(x,y,qle))

def upper_center(+q: Nat,+b: Nat,+d: Nat,+n: Nat,+r: Nat,+k: Nat,
    edge: {Nat.mul(q,b) == k : Nat},hi: N.lt(n,k),fit: N.lt(r,d)) -> N.lt(Nat.double(Nat.add(Nat.mul(n,d),r)),Cell.center(q,Nat.mul(b,d))):
  +x = Nat.add(Nat.mul(n,d),r)
  +y = Nat.mul(Nat.mul(q,b),d)
  +below = Strict.lt_right_at(n,k,Nat.mul(q,b),Equal.sym(Nat,Nat.mul(q,b),k,edge),hi)
  Strict.lt_right_at(Nat.double(x),Nat.double(y),Cell.center(q,Nat.mul(b,d)),Equal.sym(Nat,Cell.center(q,Nat.mul(b,d)),Nat.double(y),center(q,b,d)),
    N.double_lt_double(x,y,Rem.rem_lt(d,n,r,Nat.mul(q,b),below,fit)))

def lower(+even: Bool,+m: Nat,+q: Nat,+point: Nat,+span: Nat,pos: N.lt(0n,span),floor: N.le(Cell.center(q,span),point),
    proof: Cell.Cell(even,m,point,span)) -> N.le(q,m):
  (_,hi) = proof
  Cell.upper_excludes(Nat.is_lt(m,q),q,m,point,span,pos,floor,Cell.weak(even,point,Cell.midpoint(m,span),hi),{==})

def upper(+even: Bool,+m: Nat,+q: Nat,+cap: Nat,+point: Nat,+span: Nat,+pos: N.lt(0n,span),
    +index: {1n+q == cap : Nat},ceil: N.lt(point,Cell.center(cap,span)),proof: Cell.Cell(even,m,point,span)) -> N.le(m,cap):
  (lo,_) = proof
  %index : N.le(m,_)
  Cell.lower_excludes(Nat.is_lt(1n+q,m),q,m,point,span,pos,
    (%Equal.sym(Nat,1n+q,cap,index) : N.lt(point,Cell.center(_,span)); ceil),
    Cell.weak(even,Cell.center(m,span),Nat.add(point,span),lo),{==})
