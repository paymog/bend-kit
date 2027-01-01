import Base
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-left-cell-proof.bend as Left
import ./decimal-print-interval-proof.bend as End
import bend-mathlib@0.8.0.0/nat.bend as N

def center_agrees(+m: Nat,+d: Nat) -> {Cell.center(m,Nat.double(d)) == Cell.center(Nat.double(m),d) : Nat}:
  +p = Nat.add(d,d)
  Equal.trans(Nat,Cell.center(m,Nat.double(d)),Nat.mul(m,Nat.double(p)),Cell.center(Nat.double(m),d),
    Equal.cong(Nat,Nat,x => Nat.mul(m,x),Nat.add(Nat.double(d),Nat.double(d)),Nat.double(p),Equal.sym(Nat,Nat.double(p),Nat.add(Nat.double(d),Nat.double(d)),N.double_add(d,d))),
    Equal.trans(Nat,Nat.mul(m,Nat.double(p)),Nat.double(Nat.mul(m,p)),Nat.mul(Nat.double(m),p),N.mul_double(m,p),
      N.double_mul(m,p)))

def wide_lower(+m: Nat,+d: Nat,+x: Nat,lower: N.le(Cell.center(m,Nat.double(d)),x)) -> N.le(Cell.center(m,Nat.double(d)),Nat.add(x,Nat.double(d))):
  N.le_trans(Cell.center(m,Nat.double(d)),x,Nat.add(x,Nat.double(d)),lower,N.le_add_right(x,Nat.double(d)))

def fine_upper(+m: Nat,+d: Nat,+x: Nat,upper: N.lt(x,Cell.center(m,Nat.double(d)))) -> N.le(x,Cell.midpoint(Nat.double(m),d)):
  +c = Cell.center(Nat.double(m),d)
  +below : N.lt(x,c) = (%center_agrees(m,d) : N.lt(x,_); upper)
  N.le_of_lt(x,Nat.add(c,d),N.lt_of_lt_of_le(x,c,Nat.add(c,d),below,N.le_add_right(c,d)))

def fit_fine(+m: Nat,+d: Nat,+x: Nat,lower: N.le(Cell.center(m,Nat.double(d)),Nat.add(x,d)),upper: N.lt(x,Cell.center(m,Nat.double(d)))) ->
    Cell.Cell(True{},Nat.double(m),x,d):
  ((%center_agrees(m,d) : N.le(_,Nat.add(x,d)); lower),fine_upper(m,d,x,upper))

def fit_wide(+m: Nat,+d: Nat,+x: Nat,lower: N.le(Cell.center(m,Nat.double(d)),x),upper: N.le(x,Cell.midpoint(m,Nat.double(d)))) ->
    Cell.Cell(True{},m,x,Nat.double(d)):
  (wide_lower(m,d,x,lower),upper)

def Neighbor(below: Bool,+m: Nat,+d: Nat,+x: Nat) -> Data:
  match below:
    case True{}: Cell.Cell(True{},Nat.double(m),x,d)
    case False{}: Cell.Cell(True{},m,x,Nat.double(d))

def choose(below: Bool,+m: Nat,+d: Nat,+x: Nat,side: {Nat.is_lt(x,Cell.center(m,Nat.double(d))) == below : Bool},
    lo: N.le(Cell.center(m,Nat.double(d)),Nat.add(x,d)),hi: N.le(x,Cell.midpoint(m,Nat.double(d)))) ->
    Neighbor(below,m,d,x):
  match below:
    case True{}: fit_fine(m,d,x,lo,side)
    case False{}: fit_wide(m,d,x,N.le_of_not_lt(x,Cell.center(m,Nat.double(d)),side),hi)

def below_scaled(even: Bool,+x: Nat,+y: Nat,+f: Nat,pos: N.lt(0n,f)) ->
    {End.below(even,Nat.mul(x,f),Nat.mul(y,f)) == End.below(even,x,y) : Bool}:
  match even:
    case True{}: Equal.cong(Cmp,Bool,Cmp.is_le,Nat.cmp(Nat.mul(x,f),Nat.mul(y,f)),Nat.cmp(x,y),Left.compare(x,y,f,pos))
    case False{}: Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(Nat.mul(x,f),Nat.mul(y,f)),Nat.cmp(x,y),Left.compare(x,y,f,pos))

def center_scaled(+q: Nat,+d: Nat,+f: Nat) -> {Cell.center(q,Nat.mul(d,f)) == Nat.mul(Cell.center(q,d),f) : Nat}:
  +p = Cell.center(q,d)
  %Equal.sym(Nat,Nat.add(Nat.mul(d,f),Nat.mul(d,f)),Nat.mul(Nat.add(d,d),f),Equal.sym(Nat,Nat.mul(Nat.add(d,d),f),Nat.add(Nat.mul(d,f),Nat.mul(d,f)),N.add_mul(d,d,f))) :
    {Nat.mul(q,_) == Nat.mul(p,f) : Nat}
  Equal.sym(Nat,Nat.mul(p,f),Nat.mul(q,Nat.mul(Nat.add(d,d),f)),N.mul_assoc(q,Nat.add(d,d),f))

def mid_scaled(+q: Nat,+d: Nat,+f: Nat) -> {Cell.midpoint(q,Nat.mul(d,f)) == Nat.mul(Cell.midpoint(q,d),f) : Nat}:
  +c = Cell.center(q,d)
  +a = Cell.center(q,Nat.mul(d,f))
  %Equal.sym(Nat,a,Nat.mul(c,f),center_scaled(q,d,f)) : {Nat.add(_,Nat.mul(d,f)) == Nat.mul(Nat.add(c,d),f) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.add(c,d),f),Nat.add(Nat.mul(c,f),Nat.mul(d,f)),N.add_mul(c,d,f))

def scaled(+even: Bool,+q: Nat,+x: Nat,+d: Nat,+f: Nat,+pos: N.lt(0n,f),cell: Cell.Cell(even,q,x,d)) ->
    Cell.Cell(even,q,Nat.mul(x,f),Nat.mul(d,f)):
  (lo,hi) = cell
  ((%Equal.sym(Nat,Cell.center(q,Nat.mul(d,f)),Nat.mul(Cell.center(q,d),f),center_scaled(q,d,f)) : {End.below(even,_,Nat.add(Nat.mul(x,f),Nat.mul(d,f))) == True{} : Bool}
    %Equal.sym(Nat,Nat.add(Nat.mul(x,f),Nat.mul(d,f)),Nat.mul(Nat.add(x,d),f),Equal.sym(Nat,Nat.mul(Nat.add(x,d),f),Nat.add(Nat.mul(x,f),Nat.mul(d,f)),N.add_mul(x,d,f))) :
      {End.below(even,Nat.mul(Cell.center(q,d),f),_) == True{} : Bool}
    %Equal.sym(Bool,End.below(even,Nat.mul(Cell.center(q,d),f),Nat.mul(Nat.add(x,d),f)),End.below(even,Cell.center(q,d),Nat.add(x,d)),
      below_scaled(even,Cell.center(q,d),Nat.add(x,d),f,pos)) : {_ == True{} : Bool}
    lo),
   (%Equal.sym(Nat,Cell.midpoint(q,Nat.mul(d,f)),Nat.mul(Cell.midpoint(q,d),f),mid_scaled(q,d,f)) : {End.below(even,Nat.mul(x,f),_) == True{} : Bool}
    %Equal.sym(Bool,End.below(even,Nat.mul(x,f),Nat.mul(Cell.midpoint(q,d),f)),End.below(even,x,Cell.midpoint(q,d)),
      below_scaled(even,x,Cell.midpoint(q,d),f,pos)) : {_ == True{} : Bool}
    hi))

# An interior significand cannot move the reader into the neighboring binade.
def interior_lo(+floor: Nat,+m: Nat,+x: Nat,+d: Nat,above: N.lt(floor,m),
    lower: N.le(Cell.center(m,d),Nat.add(x,d))) -> N.le(Cell.midpoint(floor,d),x):
  +edge = Cell.midpoint(floor,d)
  +a = Cell.center(1n+floor,d)
  +b = Cell.center(m,d)
  +next = N.mul_le_mul_right(1n+floor,m,Nat.add(d,d),N.succ_le_of_lt(floor,m,above))
  Cell.drop_le(Nat.is_lt(x,edge),edge,x,d,{==},
    (%Cell.next_center(floor,d) : N.le(_,Nat.add(x,d)); N.le_trans(a,b,Nat.add(x,d),next,lower)))

def interior_hi(+top: Nat,+m: Nat,+x: Nat,+d: Nat,pos: N.lt(0n,d),below: N.lt(m,top),upper: N.le(x,Cell.midpoint(m,d))) ->
    N.lt(x,Cell.center(top,d)):
  +a = Cell.midpoint(m,d)
  +b = Cell.center(1n+m,d)
  +c = Cell.center(top,d)
  N.lt_of_lt_of_le(x,b,c,N.lt_of_le_of_lt(x,a,b,upper,Cell.below_center(d,m,pos)),
    N.mul_le_mul_right(1n+m,top,Nat.add(d,d),N.succ_le_of_lt(m,top,below)))

def interior(+even: Bool,+floor: Nat,+top: Nat,+m: Nat,+x: Nat,+d: Nat,pos: N.lt(0n,d),above: N.lt(floor,m),below: N.lt(m,top),
    cell: Cell.Cell(even,m,x,d)) -> N.le(Cell.center(floor,d),x) & N.lt(x,Cell.center(top,d)):
  (lo,hi) = cell
  (N.le_trans(Cell.center(floor,d),Cell.midpoint(floor,d),x,N.le_add_right(Cell.center(floor,d),d),
      interior_lo(floor,m,x,d,above,Cell.weak(even,Cell.center(m,d),Nat.add(x,d),lo))),
    interior_hi(top,m,x,d,pos,below,Cell.weak(even,x,Cell.midpoint(m,d),hi)))

def finer_binade(+m: Nat,+d: Nat,+x: Nat,mp: N.lt(m,Nat.double(m)),
    below: N.lt(x,Cell.center(m,Nat.double(d))),lower: N.le(Cell.center(m,Nat.double(d)),Nat.add(x,d))) ->
    N.le(Cell.center(m,d),x) & N.lt(x,Cell.center(Nat.double(m),d)):
  +lo : N.le(Cell.center(Nat.double(m),d),Nat.add(x,d)) = (%center_agrees(m,d) : N.le(_,Nat.add(x,d)); lower)
  (N.le_trans(Cell.center(m,d),Cell.midpoint(m,d),x,N.le_add_right(Cell.center(m,d),d),interior_lo(m,Nat.double(m),x,d,mp,lo)),
    (%center_agrees(m,d) : N.lt(x,_); below))
