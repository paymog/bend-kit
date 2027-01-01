import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap-slots-proof.bend as S
import ./aheap-model.bend as H
import ./aheap-index-proof.bend as J
import ./aheap-mass-proof.bend as W
import ./aheap-order-proof.bend as R

def parent(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +i: Nat, +x: T, h: N.le(2n,i), p: R.Parent(~T,~le,s,xs,i,x)) ->
    {le(M.at(T,s,xs,Nat.div(i,2n)),x) == True{} : Bool}:
  match i:
    case 0n:
      Empty.absurd({le(M.at(T,s,xs,0n),x) == True{} : Bool},N.lt_zero(0n)(h))
    case 1n:
      Empty.absurd({le(M.at(T,s,xs,0n),x) == True{} : Bool},N.lt_zero(0n)(h))
    case 2n+k:
      p

def revised(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T, +j: Nat,
    +hi: N.le(j,n), +lo: N.le(2n,j), +before: R.Before(~T,~le,s,xs,n,i), +up: R.Parent(~T,~le,s,xs,i,x), +down: R.Children(~T,~le,s,xs,n,i,x)) ->
    {le(M.at(T,s,M.write(T,s,i,xs,x),Nat.div(j,2n)),M.at(T,s,M.write(T,s,i,xs,x),j)) == True{} : Bool}:
  +ys = M.write(T,s,i,xs,x)
  +p = Nat.div(j,2n)
  W.split({le(M.at(T,s,ys,p),M.at(T,s,ys,j)) == True{} : Bool},Nat.is_eq(i,j),
    +e => (%Equal.sym(Nat,i,j,N.eq_of_is_eq(i,j,e)) : {le(M.at(T,s,M.write(T,s,_,xs,x),p),M.at(T,s,M.write(T,s,_,xs,x),j)) == True{} : Bool}
      %Equal.sym(T,M.at(T,s,M.write(T,s,j,xs,x),p),M.at(T,s,xs,p),S.other(T,s,xs,j,p,x,S.neq.gt(j,p,J.parent_lt(j,lo)))) :
        {le(_,M.at(T,s,M.write(T,s,j,xs,x),j)) == True{} : Bool}
      %Equal.sym(T,M.at(T,s,M.write(T,s,j,xs,x),j),x,S.same(T,s,xs,j,x)) : {le(M.at(T,s,xs,p),_) == True{} : Bool}
      parent(~T,~le,s,xs,j,x,lo,(%N.eq_of_is_eq(i,j,e) : R.Parent(~T,~le,s,xs,_,x); up))),
    +ne => (%Equal.sym(T,M.at(T,s,ys,j),M.at(T,s,xs,j),S.other(T,s,xs,i,j,x,ne)) : {le(M.at(T,s,ys,p),_) == True{} : Bool}
      W.split({le(M.at(T,s,ys,p),M.at(T,s,xs,j)) == True{} : Bool},Nat.is_eq(i,p),
        +e => (%N.eq_of_is_eq(i,p,e) : {le(M.at(T,s,ys,_),M.at(T,s,xs,j)) == True{} : Bool}
          %Equal.sym(T,M.at(T,s,ys,i),x,S.same(T,s,xs,i,x)) : {le(_,M.at(T,s,xs,j)) == True{} : Bool}
          R.child(~T,~le,~trans,s,xs,n,p,j,x,hi,(%N.eq_of_is_eq(i,p,e) : R.Children(~T,~le,s,xs,n,_,x); down),J.side(j),
            R.previous(~T,~le,s,xs,n,i,j,before,lo,hi,ne))),
        +diff => (%Equal.sym(T,M.at(T,s,ys,p),M.at(T,s,xs,p),S.other(T,s,xs,i,p,x,diff)) : {le(_,M.at(T,s,xs,j)) == True{} : Bool}
          R.previous(~T,~le,s,xs,n,i,j,before,lo,hi,ne)))))

def at(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T, +j: Nat,
    hi: N.le(j,n), before: R.Before(~T,~le,s,xs,n,i), up: R.Parent(~T,~le,s,xs,i,x), down: R.Children(~T,~le,s,xs,n,i,x)) ->
    H.Edge(~T,~le,s,M.write(T,s,i,xs,x),j):
  match j:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n+ +k:
      revised(~T,~le,~trans,s,xs,n,i,x,2n+k,hi,N.zero_le(k),before,up,down)

def place(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T,
    +before: R.Before(~T,~le,s,xs,n,i), +up: R.Parent(~T,~le,s,xs,i,x), +down: R.Children(~T,~le,s,xs,n,i,x)) ->
    H.Order(~T,~le,s,M.write(T,s,i,xs,x),n):
  S.tab(~(j => H.Edge(~T,~le,s,M.write(T,s,i,xs,x),j)), ~n,
    ~(+j => lo => hi => at(~T,~le,~trans,s,xs,n,i,x,j,hi,before,up,down)), n, N.le_refl(n))
