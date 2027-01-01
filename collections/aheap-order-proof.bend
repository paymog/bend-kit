import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap-slots-proof.bend as S
import ./aheap-model.bend as H
import ./aheap-index-proof.bend as J
import ./aheap-mass-proof.bend as W

def Parent(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, i: Nat, +x: T) -> Data:
  match i:
    case 0n:
      Unit
    case 1n:
      Unit
    case 2n+k:
      {le(M.at(T,s,xs,Nat.div(2n+k,2n)),x) == True{} : Bool}

type Prior<-n: Nat, -i: Nat, -All: Data, -Prefix: Data> is Data:
  Existing{order: All}
  Fresh{last: {i == n : Nat}, prefix: Prefix}

def prev(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def Before(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat) -> Data:
  Prior<n,i,H.Order(~T,~le,s,xs,n),H.Order(~T,~le,s,xs,prev(n))>

type Under<-n: Nat, -i: Nat, -Smaller: Data, -Left: Data, -Right: Data> is Data:
  Leaf{none: N.lt(n,Nat.double(i))}
  Raised{smaller: Smaller}
  Sunk{left: Left, right: Right}

def Children(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T) -> Data:
  Under<n,i,{le(x,M.at(T,s,xs,i)) == True{} : Bool},{le(x,M.at(T,s,xs,Nat.double(i))) == True{} : Bool},
    {le(x,M.at(T,s,xs,1n+Nat.double(i))) == True{} : Bool}>

def refl(~T: Data, ~le: T -> T -> Bool, ~total: O.Total(~T,~le), +x: T) -> {le(x,x) == True{} : Bool}:
  W.split({le(x,x) == True{} : Bool},le(x,x),+e=>e,+e=>total(x,x,e))

def strict(+j: Nat, +n: Nat, hi: N.le(j,n), ne: {Nat.is_eq(n,j) == False{} : Bool}) -> N.lt(j,n):
  W.split(N.lt(j,n),Nat.is_lt(j,n),+e=>e,+e=>
    Empty.absurd(N.lt(j,n),N.lt_zero(0n)(Equal.trans(Bool,False{},Nat.is_eq(n,j),True{},Equal.sym(Bool,Nat.is_eq(n,j),False{},ne),
      (%Equal.sym(Nat,n,j,N.le_antisymm(n,j,N.le_of_not_lt(j,n,e),hi)) : {Nat.is_eq(_,j) == True{} : Bool}; N.is_eq_refl(j))))))

def pred(+j: Nat, n: Nat, h: N.lt(j,n)) -> N.le(j,prev(n)):
  match n:
    case 0n:
      Empty.absurd(N.le(j,0n),N.lt_zero(j)(h))
    case 1n+p:
      N.le_of_lt_succ(j,p,h)

def edge(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +n: Nat, +j: Nat,
    order: H.Order(~T,~le,s,xs,n), lo: N.le(2n,j), hi: N.le(j,n)) ->
    {le(M.at(T,s,xs,Nat.div(j,2n)),M.at(T,s,xs,j)) == True{} : Bool}:
  match j:
    case 0n:
      Empty.absurd({le(M.at(T,s,xs,0n),M.at(T,s,xs,0n)) == True{} : Bool},N.lt_zero(0n)(lo))
    case 1n:
      Empty.absurd({le(M.at(T,s,xs,0n),M.at(T,s,xs,1n)) == True{} : Bool},N.lt_zero(0n)(lo))
    case 2n+ +k:
      S.at(~(i=>H.Edge(~T,~le,s,xs,i)),n,2n+k,order,{==},hi)

def previous(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +j: Nat,
    before: Before(~T,~le,s,xs,n,i), lo: N.le(2n,j), hi: N.le(j,n), ne: {Nat.is_eq(i,j) == False{} : Bool}) ->
    {le(M.at(T,s,xs,Nat.div(j,2n)),M.at(T,s,xs,j)) == True{} : Bool}:
  match before:
    case Existing{ord}:
      edge(~T,~le,s,xs,n,j,ord,lo,hi)
    case Fresh{eq,ord}:
      edge(~T,~le,s,xs,prev(n),j,ord,lo,pred(j,n,strict(j,n,hi,(%eq : {Nat.is_eq(_,j) == False{} : Bool}; ne))))

def child(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +j: Nat, +x: T,
    hi: N.le(j,n), bound: Children(~T,~le,s,xs,n,i,x), side: J.Side<j,i>, old: {le(M.at(T,s,xs,i),M.at(T,s,xs,j)) == True{} : Bool}) ->
    {le(x,M.at(T,s,xs,j)) == True{} : Bool}:
  match bound side:
    case Leaf{none} _:
      Empty.absurd({le(x,M.at(T,s,xs,j)) == True{} : Bool},N.lt_irrefl(n)(N.lt_of_lt_of_le(n,Nat.double(i),n,none,N.le_trans(Nat.double(i),j,n,J.lower(j,i,side),hi))))
    case Raised{smaller} _:
      trans(x,M.at(T,s,xs,i),M.at(T,s,xs,j),smaller,old)
    case Sunk{a,b} J.Left{eq}:
      %Equal.sym(Nat,j,Nat.double(i),eq) : {le(x,M.at(T,s,xs,_)) == True{} : Bool}
      a
    case Sunk{a,b} J.Right{eq}:
      %Equal.sym(Nat,j,1n+Nat.double(i),eq) : {le(x,M.at(T,s,xs,_)) == True{} : Bool}
      b
