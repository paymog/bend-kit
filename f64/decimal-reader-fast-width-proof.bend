import Base
import ./decimal-print-interval-proof.bend as End
import ./decimal-reader-fast-interval-proof.bend as Fast
import ./decimal-retained-proof.bend as Round
import bend-mathlib@0.8.0.0/nat.bend as N

def at_most(even: Bool,+x: Nat,+hi: Nat,fit: {End.below(even,x,hi) == True{} : Bool}) -> N.le(x,hi):
  match even:
    case True{}: fit
    case False{}: N.le_of_lt(x,hi,fit)

def centered(+m: Nat,+p: Nat,+c: Nat,balance: {c == Nat.mul(Nat.double(m),p) : Nat}) ->
    {Nat.add(c,p) == Nat.mul(1n+Nat.double(m),p) : Nat}:
  %Equal.sym(Nat,c,Nat.mul(Nat.double(m),p),balance) : {Nat.add(_,p) == Nat.mul(1n+Nat.double(m),p) : Nat}
  N.add_comm(Nat.mul(Nat.double(m),p),p)

def relative(+even: Bool,+m: Nat,+factor: Nat,+mm: Nat,+mp: Nat,+c: Nat,+x: Nat,
    width: N.lt(1n+Nat.double(m),factor),pos: N.lt(0n,mp),balance: {c == Nat.mul(Nat.double(m),mp) : Nat},
    inside: {End.below(even,x,Nat.add(c,mp)) == True{} : Bool}) -> N.lt(x,Nat.mul(Nat.add(mm,mp),factor)):
  +r = Nat.add(mm,mp)
  +v = Nat.mul(1n+Nat.double(m),mp)
  +bound = Nat.mul(factor,mp)
  +cap = Nat.mul(r,factor)
  +xle : N.le(x,v) = (%centered(m,mp,c,balance) : N.le(x,_); at_most(even,x,Nat.add(c,mp),inside))
  +bile : N.le(bound,cap) = (%N.mul_comm(mp,factor) : N.le(_,cap); N.mul_le_mul_right(mp,r,factor,N.le_add_left(mp,mm)))
  N.lt_of_lt_of_le(x,bound,cap,N.lt_of_le_of_lt(x,v,bound,xle,Round.scale_strict(1n+Nat.double(m),factor,mp,pos,width)),bile)

def delta_scale(+unit: Nat,+factor: Nat) ->
    {Nat.mul(Nat.mul(2n,unit),factor) == Nat.mul(Nat.mul(2n,factor),unit) : Nat}:
  +a = Nat.mul(Nat.mul(2n,unit),factor)
  +b = Nat.mul(2n,Nat.mul(unit,factor))
  +c = Nat.mul(2n,Nat.mul(factor,unit))
  +d = Nat.mul(Nat.mul(2n,factor),unit)
  Equal.trans(Nat,a,b,d,N.mul_assoc(2n,unit,factor),Equal.trans(Nat,b,c,d,
    Equal.cong(Nat,Nat,x => Nat.mul(2n,x),Nat.mul(unit,factor),Nat.mul(factor,unit),N.mul_comm(unit,factor)),
    Equal.sym(Nat,d,c,N.mul_assoc(2n,factor,unit))))

def exact(+even: Bool,+m: Nat,+factor: Nat,+mm: Nat,+mp: Nat,+c: Nat,+x: Nat,+rank: Nat,+unit: Nat,+hi: Nat,
    width: N.lt(1n+Nat.double(m),factor),pos: N.lt(0n,mp),balance: {c == Nat.mul(Nat.double(m),mp) : Nat},
    inside: {End.below(even,x,Nat.add(c,mp)) == True{} : Bool},room: N.le(Nat.mul(2n,factor),rank),
    lower: N.le(Nat.mul(rank,unit),x),step: {Nat.add(Nat.mul(rank,unit),Nat.mul(2n,unit)) == hi : Nat}) ->
    N.lt(hi,Nat.add(Nat.mul(rank,unit),Nat.add(mm,mp))):
  +lo = Nat.mul(rank,unit)
  +delta = Nat.mul(2n,unit)
  Fast.short(Nat.add(mm,mp),delta,lo,x,hi,factor,step,lower,relative(even,m,factor,mm,mp,c,x,width,pos,balance,inside),
    (%Equal.sym(Nat,Nat.mul(delta,factor),Nat.mul(Nat.mul(2n,factor),unit),delta_scale(unit,factor)) : N.le(_,lo);
     N.mul_le_mul_right(Nat.mul(2n,factor),rank,unit,room)))
