import Base
import ./decimal-print-interval-proof.bend as End
import ./decimal-neighbors-proof.bend as Near
import ./trunc-proof.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def Resident(+even: Bool,+c: Nat,+lower: Nat,+upper: Nat,+x: Nat) -> Type:
  {End.below(even,c,Nat.add(x,lower)) == True{} : Bool} & {End.below(even,x,Nat.add(c,upper)) == True{} : Bool}

type Endpoint<-ev: Bool,-c: Nat,-lower: Nat,-upper: Nat,-lo: Nat,-hi: Nat> is Type:
  Left{in_cell: Resident(ev,c,lower,upper,lo)}
  Right{in_cell: Resident(ev,c,lower,upper,hi)}

def move_left(even: Bool,+lo: Nat,+x: Nat,+hi: Nat,le: N.le(lo,x),proof: {End.below(even,x,hi) == True{} : Bool}) ->
    {End.below(even,lo,hi) == True{} : Bool}:
  match even:
    case True{}: N.le_trans(lo,x,hi,le,proof)
    case False{}: N.lt_of_le_of_lt(lo,x,hi,le,proof)

def move_right(even: Bool,+lo: Nat,+x: Nat,+hi: Nat,proof: {End.below(even,lo,x) == True{} : Bool},le: N.le(x,hi)) ->
    {End.below(even,lo,hi) == True{} : Bool}:
  match even:
    case True{}: N.le_trans(lo,x,hi,proof,le)
    case False{}: N.lt_of_lt_of_le(lo,x,hi,proof,le)

def reverse(even: Bool,+lo: Nat,+hi: Nat,no: {End.below(even,lo,hi) == False{} : Bool}) -> N.le(hi,lo):
  match even:
    case True{}: N.le_of_lt(hi,lo,N.lt_of_not_le(lo,hi,no))
    case False{}: N.le_of_not_lt(lo,hi,no)

def pick(left: Bool,+even: Bool,+c: Nat,+mm: Nat,+mp: Nat,+lo: Nat,+x: Nat,+hi: Nat,
    lower: N.le(lo,x),upper: N.le(x,hi),short: N.lt(hi,Nat.add(lo,Nat.add(mm,mp))),
    test: {End.below(even,c,Nat.add(lo,mm)) == left : Bool},inside: Resident(even,c,mm,mp,x)) -> Endpoint<even,c,mm,mp,lo,hi>:
  match left:
    case True{}:
      (a,b) = inside
      Left{(test,move_left(even,lo,x,Nat.add(c,mp),lower,b))}
    case False{}:
      (a,b) = inside
      +l = Nat.add(lo,mm)
      +lim = Nat.add(l,mp)
      +target = Nat.add(c,mp)
      +bridge = N.add_le_add_right(l,c,mp,reverse(even,c,l,test))
      +fit : N.lt(hi,lim) = (%Equal.sym(Nat,lim,Nat.add(lo,Nat.add(mm,mp)),N.add_assoc(lo,mm,mp)) : N.lt(hi,_); short)
      Right{(move_right(even,c,Nat.add(x,mm),Nat.add(hi,mm),a,N.add_le_add_right(x,hi,mm,upper)),
        Near.strict(even,hi,target,N.lt_of_lt_of_le(hi,lim,target,fit,bridge)))}

def enclosed(+even: Bool,+c: Nat,+mm: Nat,+mp: Nat,+lo: Nat,+x: Nat,+hi: Nat,
    lower: N.le(lo,x),upper: N.le(x,hi),short: N.lt(hi,Nat.add(lo,Nat.add(mm,mp))),
    inside: Resident(even,c,mm,mp,x)) -> Endpoint<even,c,mm,mp,lo,hi>:
  pick(End.below(even,c,Nat.add(lo,mm)),even,c,mm,mp,lo,x,hi,lower,upper,short,{==},inside)

def width_at(small: Bool,+radius: Nat,+delta: Nat,+lo: Nat,+x: Nat,+factor: Nat,
    test: {Nat.is_le(radius,delta) == small : Bool},lower: N.le(lo,x),bound: N.lt(x,Nat.mul(radius,factor)),
    gap: N.le(Nat.mul(delta,factor),lo)) -> N.lt(delta,radius):
  match small:
    case False{}: N.lt_of_not_le(radius,delta,test)
    case True{}:
      +p = Nat.mul(radius,factor)
      +q = Nat.mul(delta,factor)
      +le = N.le_trans(p,q,x,N.mul_le_mul_right(radius,delta,factor,test),N.le_trans(q,lo,x,gap,lower))
      Empty.absurd(N.lt(delta,radius),T.false_true(Equal.trans(Bool,False{},Nat.is_lt(x,p),True{},
        Equal.sym(Bool,Nat.is_lt(x,p),False{},N.not_lt_of_le(p,x,le)),bound)))

def short(+radius: Nat,+delta: Nat,+lo: Nat,+x: Nat,+hi: Nat,+factor: Nat,
    step: {Nat.add(lo,delta) == hi : Nat},lower: N.le(lo,x),bound: N.lt(x,Nat.mul(radius,factor)),
    gap: N.le(Nat.mul(delta,factor),lo)) -> N.lt(hi,Nat.add(lo,radius)):
  %step : N.lt(_,Nat.add(lo,radius))
  N.add_lt_add_left(delta,radius,lo,width_at(Nat.is_le(radius,delta),radius,delta,lo,x,factor,{==},lower,bound,gap))
