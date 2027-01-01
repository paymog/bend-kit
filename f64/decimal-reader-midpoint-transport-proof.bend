import Base
import ./decimal-neighbors-proof.bend as Printer
import ./decimal-print-interval-proof.bend as Order
import ./decimal-reader-boundary-proof.bend as Boundary
import ./decimal-reader-cell-proof.bend as Cell
import bend-mathlib@0.8.0.0/nat.bend as N

def Margins(+even: Bool,+center: Nat,+point: Nat,+mm: Nat,+mp: Nat) -> Type:
  {Order.below(even,center,Nat.add(point,mm)) == True{} : Bool} &
  {Order.below(even,point,Nat.add(center,mp)) == True{} : Bool}

def transport_le(+even: Bool,+x: Nat,+y: Nat,+z: Nat,+a: Nat,+b: Nat,+c: Nat,+f: Nat,+g: Nat,
    f_pos: N.lt(0n,f),g_pos: N.lt(0n,g),
    first: {Nat.mul(x,f) == Nat.mul(a,g) : Nat},second: {Nat.mul(y,f) == Nat.mul(b,g) : Nat},third: {Nat.mul(z,f) == Nat.mul(c,g) : Nat},
    lo: {Order.below(even,x,Nat.add(y,z)) == True{} : Bool}) -> {Order.below(even,a,Nat.add(b,c)) == True{} : Bool}:
  +y1 = Nat.mul(y,f)
  +z1 = Nat.mul(z,f)
  +x1 = Nat.mul(x,f)
  +a1 = Nat.mul(a,g)
  +b1 = Nat.mul(b,g)
  +c1 = Nat.mul(c,g)
  +s1 = Nat.mul(Nat.add(y,z),f)
  +s2 = Nat.mul(Nat.add(b,c),g)
  %Boundary.below_scaled(even,a,Nat.add(b,c),g,g_pos) : {_ == True{} : Bool}
  %Equal.sym(Nat,s2,Nat.add(b1,c1),N.add_mul(b,c,g)) : {Order.below(even,a1,_) == True{} : Bool}
  %first : {Order.below(even,_,Nat.add(b1,c1)) == True{} : Bool}
  %second : {Order.below(even,x1,Nat.add(_,c1)) == True{} : Bool}
  %third : {Order.below(even,x1,Nat.add(y1,_)) == True{} : Bool}
  %N.add_mul(y,z,f) : {Order.below(even,x1,_) == True{} : Bool}
  %Equal.sym(Bool,Order.below(even,x1,s1),Order.below(even,x,Nat.add(y,z)),Boundary.below_scaled(even,x,Nat.add(y,z),f,f_pos)) : {_ == True{} : Bool}
  lo

def transport(+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+C: Nat,+center: Nat,+point: Nat,+left: Nat,+right: Nat,+f: Nat,+g: Nat,
    +f_pos: N.lt(0n,f),+g_pos: N.lt(0n,g),
    +center_eq: {Nat.mul(n,f) == Nat.mul(center,g) : Nat},+point_eq: {Nat.mul(Nat.mul(C,s),f) == Nat.mul(point,g) : Nat},
    left_eq: {Nat.mul(mm,f) == Nat.mul(left,g) : Nat},right_eq: {Nat.mul(mp,f) == Nat.mul(right,g) : Nat},
    proof: Printer.Contains(even,n,s,mm,mp,C)) -> Margins(even,center,point,left,right):
  (lo,hi) = proof
  +z = Nat.mul(C,s)
  (transport_le(even,n,z,mm,center,point,left,f,g,f_pos,g_pos,center_eq,point_eq,left_eq,lo),
    transport_le(even,z,n,mp,point,center,right,f,g,f_pos,g_pos,point_eq,center_eq,right_eq,hi))

def symmetric(+even: Bool,+m: Nat,+x: Nat,+d: Nat,proof: Margins(even,Cell.center(m,d),x,d,d)) -> Cell.Cell(even,m,x,d):
  (lo,hi) = proof
  (lo,hi)

def asymmetric(+m: Nat,+x: Nat,+d: Nat,proof: Margins(True{},Cell.center(m,Nat.double(d)),x,d,Nat.double(d))) ->
    Boundary.Neighbor(Nat.is_lt(x,Cell.center(m,Nat.double(d))),m,d,x):
  (lo,hi) = proof
  Boundary.choose(Nat.is_lt(x,Cell.center(m,Nat.double(d))),m,d,x,{==},lo,hi)
