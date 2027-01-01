import Base
import ./decimal-print-interval-proof.bend as End
import bend-mathlib@0.8.0.0/nat.bend as N

def reversed(a: Nat,b: Nat,even: Bool) -> {End.above(even,a,b) == End.below(even,b,a) : Bool}:
  match a b:
    case 0n 0n:
      match even:
        case True{}: {==}
        case False{}: {==}
    case 0n 1n+q:
      match even:
        case True{}: {==}
        case False{}: {==}
    case 1n+p 0n:
      match even:
        case True{}: {==}
        case False{}: {==}
    case 1n+p 1n+q:
      match even:
        case True{}: reversed(p,q,True{})
        case False{}: reversed(p,q,False{})

def add(even: Bool,+a: Nat,+b: Nat,+term: Nat,h: {End.below(even,a,b) == True{} : Bool}) ->
    {End.below(even,Nat.add(term,a),Nat.add(term,b)) == True{} : Bool}:
  match even:
    case True{}: N.add_le_add_left(a,b,term,h)
    case False{}: N.add_lt_add_left(a,b,term,h)

def strict(even: Bool,+a: Nat,+b: Nat,h: N.lt(a,b)) -> {End.below(even,a,b) == True{} : Bool}:
  match even:
    case True{}: N.le_of_lt(a,b,h)
    case False{}: h

def Contains(+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+d: Nat) -> Type:
  {End.below(even,n,Nat.add(Nat.mul(d,s),mm)) == True{} : Bool} &
  {End.below(even,Nat.mul(d,s),Nat.add(n,mp)) == True{} : Bool}

def down(+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+d: Nat,+r: Nat,+step: {Nat.add(Nat.mul(d,s),r) == n : Nat},
    stop: {End.below(even,r,mm) == True{} : Bool},margin: N.lt(0n,mp)) -> Contains(even,n,s,mm,mp,d):
  +p = Nat.mul(d,s)
  +le : N.le(p,n) = (%step : N.le(p,_); N.le_add_right(p,r))
  +more : N.lt(n,Nat.add(n,mp)) = (%N.add_zero(n) : N.lt(_,Nat.add(n,mp)); N.add_lt_add_left(0n,mp,n,margin))
  ((%step : {End.below(even,_,Nat.add(p,mm)) == True{} : Bool}; add(even,r,mm,p,stop)),
    strict(even,p,Nat.add(n,mp),N.lt_of_le_of_lt(p,n,Nat.add(n,mp),le,more)))

def up(+even: Bool,+n: Nat,+s: Nat,+mm: Nat,+mp: Nat,+d: Nat,+r: Nat,+step: {Nat.add(Nat.mul(d,s),r) == n : Nat},
    stop: {End.above(even,Nat.add(r,mp),s) == True{} : Bool},fit: N.lt(r,s)) -> Contains(even,n,s,mm,mp,1n+d):
  +p = Nat.mul(d,s)
  +q = Nat.add(p,s)
  +a = Nat.mul(1n+d,s)
  +lo : N.lt(n,q) = (%step : N.lt(_,q); N.add_lt_add_left(r,s,p,fit))
  +le : N.le(q,Nat.add(a,mm)) = (%Equal.sym(Nat,a,q,N.succ_mul(d,s)) : N.le(q,Nat.add(_,mm)); N.le_add_right(q,mm))
  +upper : {End.below(even,s,Nat.add(r,mp)) == True{} : Bool} = (%reversed(Nat.add(r,mp),s,even) : {_ == True{} : Bool}; stop)
  (strict(even,n,Nat.add(a,mm),N.lt_of_lt_of_le(n,q,Nat.add(a,mm),lo,le)),
    (%Equal.sym(Nat,a,q,N.succ_mul(d,s)) : {End.below(even,_,Nat.add(n,mp)) == True{} : Bool}
     %step : {End.below(even,q,Nat.add(_,mp)) == True{} : Bool}
     %Equal.sym(Nat,Nat.add(Nat.add(p,r),mp),Nat.add(p,Nat.add(r,mp)),N.add_assoc(p,r,mp)) : {End.below(even,q,_) == True{} : Bool}
     add(even,s,Nat.add(r,mp),p,upper)))
