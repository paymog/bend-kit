import Base
import ./decimal-reader-midpoint-transport-proof.bend as Move
import ./decimal-reader-cell-proof.bend as Cell
import ./round-forward-midpoint-proof.bend as Grid
import ./round-forward-stationary-proof.bend as Stationary
import ./decimal-cache-product-interval-proof.bend as Cast
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Margins(+even: Bool,+m: Nat,+n: Nat,+d: Nat,+k: Nat,+t: Nat) -> Type:
  Move.Margins(even,Nat.mul(Nat.mul(m,L.pow2(Nat.add(t,1n))),Nat.mul(L.pow2(k),d)),Nat.mul(n,2n),Nat.mul(L.pow2(k),d),Nat.mul(L.pow2(t),Nat.mul(L.pow2(k),d)))

def regular(+even: Bool,+m: Nat,+n: Nat,+d: Nat,+k: Nat,
    inside: Cell.Cell(even,m,Nat.double(n),Nat.mul(L.pow2(k),d))) -> Margins(even,m,n,d,k,0n):
  Grid.from_cell(even,m,n,Nat.mul(L.pow2(k),d),inside)

def carried(+m: Nat,+carry: Nat,+n: Nat,+d: Nat,+k: Nat,span: {Nat.double(m) == carry : Nat},
    inside: Cell.Cell(True{},carry,Nat.double(n),Nat.mul(L.pow2(k),d))) -> Margins(True{},m,n,d,k,1n):
  Grid.carried(m,carry,n,Nat.mul(L.pow2(k),d),span,inside)

def fine_span(+d: Nat,+k: Nat,+old: Nat,power: {L.pow2(old) == Nat.double(L.pow2(k)) : Nat}) ->
    {Nat.mul(L.pow2(old),d) == Nat.double(Nat.mul(L.pow2(k),d)) : Nat}:
  +w = L.pow2(old)
  +f = L.pow2(k)
  Equal.trans(Nat,Nat.mul(w,d),Nat.mul(Nat.double(f),d),Nat.double(Nat.mul(f,d)),
    Equal.cong(Nat,Nat,t => Nat.mul(t,d),w,Nat.double(f),power),Equal.sym(Nat,Nat.double(Nat.mul(f,d)),Nat.mul(Nat.double(f),d),N.double_mul(f,d)))

def stationary(+m: Nat,+n: Nat,+d: Nat,+k: Nat,+old: Nat,
    power: {L.pow2(old) == Nat.double(L.pow2(k)) : Nat},lo: N.le(Cell.center(m,Nat.mul(L.pow2(old),d)),Nat.double(n)),
    inside: Cell.Cell(True{},m,Nat.double(n),Nat.mul(L.pow2(old),d))) -> Margins(True{},m,n,d,k,1n):
  +w = Nat.mul(L.pow2(old),d)
  +f = Nat.mul(L.pow2(k),d)
  +span = fine_span(d,k,old,power)
  +cast : Cell.Cell(True{},m,Nat.double(n),Nat.double(f)) = (%span : Cell.Cell(True{},m,Nat.double(n),_); inside)
  Stationary.exact(m,n,f,Cast.le_left_at(Cell.center(m,Nat.double(f)),Cell.center(m,w),Nat.double(n),
    Equal.cong(Nat,Nat,t => Cell.center(m,t),Nat.double(f),w,Equal.sym(Nat,w,Nat.double(f),span)),lo),cast)
