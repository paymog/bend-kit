import Base
import ./round-forward-grid-proof.bend as Forward
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-rational-round-proof.bend as Rational
import ./round-even-proof.bend as Even
import ./round-remainder-proof.bend as Rem
import bend-mathlib@0.8.0.0/nat.bend as N

def grid(+q: Nat,+lo: Nat,+half: Nat,+sticky: Bool) -> Nat:
  Forward.bumped(q,Even.nearest(Nat.cmp(lo,half),False{},Cell.odd(q),sticky))

def at_rank(+a: Nat,+b: Nat,+x: Nat,+d: Nat,rank: {a == b : Nat},proof: Cell.Cell(Bool.not(Cell.odd(a)),a,x,d)) ->
    Cell.Cell(Bool.not(Cell.odd(b)),b,x,d):
  %rank : Cell.Cell(Bool.not(Cell.odd(_)),_,x,d)
  proof

def compare_at(+q: Nat,+x: Nat,+span: Nat,+h: Nat,+rest: Nat,+lo: Nat,+half: Nat,+sticky: Bool,
    cmp: {Nat.cmp(x,Cell.midpoint(q,span)) == Nat.cmp(rest,h) : Cmp},
    align: {Even.nearest(Nat.cmp(lo,half),False{},Cell.odd(q),sticky) == Even.nearest(Nat.cmp(rest,h),False{},Cell.odd(q),False{}) : Bool}) ->
    {Forward.bumped(q,Cell.decision(q,x,span)) == grid(q,lo,half,sticky) : Nat}:
  +a = Cell.decision(q,x,span)
  +b = Even.nearest(Nat.cmp(rest,h),False{},Cell.odd(q),False{})
  +c = Even.nearest(Nat.cmp(lo,half),False{},Cell.odd(q),sticky)
  Equal.cong(Bool,Nat,k => Forward.bumped(q,k),a,c,
    Equal.trans(Bool,a,b,c,Equal.cong(Cmp,Bool,k => Even.nearest(k,False{},Cell.odd(q),False{}),Nat.cmp(x,Cell.midpoint(q,span)),Nat.cmp(rest,h),cmp),
      Equal.sym(Bool,c,b,align)))

def exact(+q: Nat,+lo: Nat,+half: Nat,+d: Nat,+r: Nat,+sticky: Bool,+dp: N.lt(0n,d),hp: N.lt(0n,half),
    small: N.lt(lo,Nat.double(half)),+fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool}) ->
    Cell.Cell(Bool.not(Cell.odd(grid(q,lo,half,sticky))),grid(q,lo,half,sticky),
      Nat.double(Nat.add(Nat.mul(q,Nat.double(Nat.mul(half,d))),Nat.add(Nat.mul(lo,d),r))),Nat.double(Nat.mul(half,d))):
  +h = Nat.mul(half,d)
  +span = Nat.double(h)
  +rest = Nat.add(Nat.mul(lo,d),r)
  +x = Nat.double(Nat.add(Nat.mul(q,span),rest))
  +rp : N.lt(rest,span) = (%Equal.sym(Nat,span,Nat.mul(Nat.double(half),d),N.double_mul(half,d)) : N.lt(rest,_);
    Rem.rem_lt(d,lo,r,Nat.double(half),small,fit))
  +move = Rational.exact(lo,half,d,r,Cell.odd(q),sticky,dp,fit,loss)
  +selected = Forward.bumped(q,Cell.decision(q,x,span))
  at_rank(selected,grid(q,lo,half,sticky),x,span,compare_at(q,x,span,h,rest,lo,half,sticky,Grid.compare_shift(q,h,rest),move),
    Forward.exact(q,x,span,N.double_lt_double(0n,h,Grid.mul_pos(half,d,hp,dp)),Grid.floor(q,span,rest),Grid.ceil(q,span,rest,rp)))
