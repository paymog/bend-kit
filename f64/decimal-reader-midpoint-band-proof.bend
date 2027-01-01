import Base
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-boundary-proof.bend as Boundary
import ./decimal-reader-binade-proof.bend as Binade
import ./decimal-reader-grid-proof.bend as Grid
import ../bits/field-proof.bend as Field
import ../lemmas/perfect.bend as Perfect
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def edge_product(+h: Nat,+s: Nat,+d: Nat) -> {Nat.mul(L.pow2(h),Binade.edge(d,s)) == Binade.edge(d,Nat.add(h,s)) : Nat}:
  +x = L.pow2(h)
  +y = L.pow2(s)
  +p = L.pow2(Nat.add(h,s))
  Equal.trans(Nat,Nat.mul(x,Nat.mul(y,d)),Nat.mul(Nat.mul(x,y),d),Nat.mul(p,d),
    Equal.sym(Nat,Nat.mul(Nat.mul(x,y),d),Nat.mul(x,Nat.mul(y,d)),N.mul_assoc(x,y,d)),
    Equal.cong(Nat,Nat,t => Nat.mul(t,d),Nat.mul(x,y),p,Equal.sym(Nat,p,Nat.mul(x,y),Field.pow2_add(h,s))))

def center(+h: Nat,+s: Nat,+d: Nat) -> {Cell.center(L.pow2(h),Binade.edge(d,s)) == Nat.double(Binade.edge(d,Nat.add(h,s))) : Nat}:
  +m = L.pow2(h)
  +stride = Binade.edge(d,s)
  Equal.trans(Nat,Cell.center(m,stride),Nat.double(Nat.mul(m,stride)),Nat.double(Binade.edge(d,Nat.add(h,s))),Grid.doubled(m,stride),
    Equal.cong(Nat,Nat,Nat.double,Nat.mul(m,stride),Binade.edge(d,Nat.add(h,s)),edge_product(h,s,d)))

def decode_band(+n: Nat,+d: Nat,+h: Nat,+s: Nat,
    range: N.le(Cell.center(L.pow2(h),Binade.edge(d,s)),Nat.double(n)) & N.lt(Nat.double(n),Cell.center(L.pow2(1n+h),Binade.edge(d,s)))) ->
    Binade.Band<n,d,Nat.add(h,s)>:
  (low,high) = range
  +a = Binade.edge(d,Nat.add(h,s))
  +b = Binade.edge(d,1n+Nat.add(h,s))
  Binade.Band{Perfect.le_dd(a,n,(%center(h,s,d) : N.le(_,Nat.double(n)); low)),
    Perfect.lt_dd(n,b,(%center(1n+h,s,d) : N.lt(Nat.double(n),_); high))}

def interior(+even: Bool,+n: Nat,+d: Nat,+h: Nat,+s: Nat,+m: Nat,den_pos: N.lt(0n,d),
    normal: N.lt(L.pow2(h),m),below: N.lt(m,L.pow2(1n+h)),cell: Cell.Cell(even,m,Nat.double(n),Binade.edge(d,s))) -> Binade.Band<n,d,Nat.add(h,s)>:
  +stride = Binade.edge(d,s)
  decode_band(n,d,h,s,Boundary.interior(even,L.pow2(h),L.pow2(1n+h),m,Nat.double(n),stride,
    Grid.mul_pos(L.pow2(s),d,Field.pow2_pos(s),den_pos),normal,below,cell))

def next_stride(+d: Nat,+s: Nat) -> {Binade.edge(d,1n+s) == Nat.double(Binade.edge(d,s)) : Nat}:
  Equal.sym(Nat,Nat.double(Binade.edge(d,s)),Binade.edge(d,1n+s),N.double_mul(L.pow2(s),d))

def fine_rank(+n: Nat,+d: Nat,+h: Nat,+s: Nat,
    below: N.lt(Nat.double(n),Cell.center(L.pow2(h),Binade.edge(d,1n+s))),
    lower: N.le(Cell.center(L.pow2(h),Binade.edge(d,1n+s)),Nat.add(Nat.double(n),Binade.edge(d,s)))) ->
    Binade.Band<n,d,Nat.add(h,s)>:
  +m = L.pow2(h)
  +p = Binade.edge(d,s)
  +x = Nat.double(n)
  +side : N.lt(x,Cell.center(m,Nat.double(p))) = (%next_stride(d,s) : N.lt(x,Cell.center(m,_)); below)
  +lo : N.le(Cell.center(m,Nat.double(p)),Nat.add(x,p)) = (%next_stride(d,s) : N.le(Cell.center(m,_),Nat.add(x,p)); lower)
  +mp : N.lt(m,Nat.double(m)) = (
    %Equal.sym(Nat,Nat.double(m),Nat.add(m,m),N.double_eq_add(m)) : N.lt(m,_)
    N.lt_of_le_of_lt(m,Nat.add(m,0n),Nat.add(m,m),(%N.add_zero_sym(m) : N.le(m,_); N.le_refl(m)),N.add_lt_add_left(0n,m,m,Field.pow2_pos(h))))
  decode_band(n,d,h,s,Boundary.finer_binade(m,p,x,mp,side,lo))
