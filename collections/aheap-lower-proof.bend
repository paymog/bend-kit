import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-inventory-proof.bend as I
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap.bend as A
import ./aheap-array-proof.bend as B
import ./aheap-slots-proof.bend as S
import ./aheap-model.bend as H
import ./aheap-index-proof.bend as J
import ./aheap-mass-proof.bend as W
import ./aheap-order-proof.bend as R
import ./aheap-place-proof.bend as P

def root_le(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le),
    fuel: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +j: Nat, +ord: H.Order(~T,~le,s,xs,n), lo: N.lt(0n,j), +hi: N.le(j,n), room: N.le(j,fuel)) ->
    {le(M.at(T,s,xs,1n),M.at(T,s,xs,j)) == True{} : Bool}:
  match fuel j:
    case 0n _:
      Empty.absurd({le(M.at(T,s,xs,1n),M.at(T,s,xs,j)) == True{} : Bool},N.lt_zero(0n)(N.lt_of_lt_of_le(0n,j,0n,lo,room)))
    case 1n+p 0n:
      Empty.absurd({le(M.at(T,s,xs,1n),M.at(T,s,xs,0n)) == True{} : Bool},N.lt_zero(0n)(lo))
    case 1n+p 1n:
      R.refl(~T,~le,~total,M.at(T,s,xs,1n))
    case 1n+ +p 2n+ +k:
      +idx : Nat = 2n+k
      +parent = Nat.div(idx,2n)
      +lt = J.parent_lt(idx,N.zero_le(k))
      trans(M.at(T,s,xs,1n),M.at(T,s,xs,parent),M.at(T,s,xs,idx),
        root_le(~T,~le,~trans,~total,p,s,xs,n,parent,ord,J.parent_pos(idx,N.zero_le(k)),N.le_trans(parent,idx,n,N.le_of_lt(parent,idx,lt),hi),
          N.le_of_lt_succ(parent,p,N.lt_of_lt_of_le(parent,idx,1n+p,lt,room))),R.edge(~T,~le,s,xs,n,idx,ord,N.zero_le(k),hi))

def root_after(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +i: Nat, +x: T, +top: T,
    old: {le(top,M.at(T,s,xs,1n)) == True{} : Bool}, lower: {le(top,x) == True{} : Bool}) ->
    {le(top,M.at(T,s,M.write(T,s,i,xs,x),1n)) == True{} : Bool}:
  W.split({le(top,M.at(T,s,M.write(T,s,i,xs,x),1n)) == True{} : Bool},Nat.is_eq(i,1n),
    +e=>(%Equal.sym(Nat,i,1n,N.eq_of_is_eq(i,1n,e)) : {le(top,M.at(T,s,M.write(T,s,_,xs,x),1n)) == True{} : Bool}
      %Equal.sym(T,M.at(T,s,M.write(T,s,1n,xs,x),1n),x,S.same(T,s,xs,1n,x)) : {le(top,_) == True{} : Bool}; lower),
    +e=>(%Equal.sym(T,M.at(T,s,M.write(T,s,i,xs,x),1n),M.at(T,s,xs,1n),S.other(T,s,xs,i,1n,x,e)) : {le(top,_) == True{} : Bool}; old))

def root(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, n: Nat, +top: T, h: {le(top,M.at(T,s,xs,1n)) == True{} : Bool}) ->
    H.Root(~T,~le,s,xs,n,Some{top}):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      h

def parent_new(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +i: Nat, +j: Nat, +x: T, +y: T,
    eq: {Nat.div(j,2n) == i : Nat}, h: {le(y,x) == True{} : Bool}) -> R.Parent(~T,~le,s,M.write(T,s,i,xs,y),j,x):
  match j:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n+ +k:
      %Equal.sym(Nat,Nat.div(2n+k,2n),i,eq) : {le(M.at(T,s,M.write(T,s,i,xs,y),_),x) == True{} : Bool}
      %Equal.sym(T,M.at(T,s,M.write(T,s,i,xs,y),i),y,S.same(T,s,xs,i,y)) : {le(_,x) == True{} : Bool}
      h

def parent_old(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +y: T,
    ord: H.Order(~T,~le,s,xs,n), hi: N.le(i,n), h: {le(M.at(T,s,xs,i),y) == True{} : Bool}) -> R.Parent(~T,~le,s,xs,i,y):
  match i:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n+ +k:
      trans(M.at(T,s,xs,Nat.div(2n+k,2n)),M.at(T,s,xs,2n+k),y,R.edge(~T,~le,s,xs,n,2n+k,ord,N.zero_le(k),hi),h)

def remove_last(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +n: Nat, h: H.Order(~T,~le,s,xs,1n+n)) -> H.Order(~T,~le,s,xs,n):
  I.Both{last,ord} = h
  ord

def Down(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, +d: Nat, +s: T, +n: Nat, m: Nat, top: T, -a: Array<T>) -> Data:
  H.State(~T,~le,~w,A.AHeap{n,d,L.pow2(d),s,a},n,m,Some{top})

def close(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~w: T -> Nat, +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T, +m: Nat, +top: T,
    +depth: N.lt(d,32n), +fit: N.lt(n,L.pow2(d)), slots: B.Sized(T,d,xs), +lo: N.lt(0n,i), +hi: N.le(i,n),
    ord: H.Order(~T,~le,s,xs,1n+n), above: R.Parent(~T,~le,s,xs,i,x), below: R.Children(~T,~le,s,xs,n,i,x), bal: W.Balance(~T,~w,s,xs,n,i,x,m),
    old: {le(top,M.at(T,s,xs,1n)) == True{} : Bool}, lower: {le(top,x) == True{} : Bool}) ->
    Down(~T,~le,~w,d,s,n,m,top,A.put(~T,M.build(T,d,s,xs),i,x)):
  +ys = M.write(T,s,i,xs,x)
  +ok = N.lt_of_le_of_lt(i,n,L.pow2(d),hi,fit)
  %Equal.sym(Array<T>,A.put(~T,M.build(T,d,s,xs),i,x),M.build(T,d,s,ys),B.put(~T,d,s,xs,i,x,depth,ok)) : Down(~T,~le,~w,d,s,n,m,top,_)
  H.Packed{d,s,ys,depth,fit,B.write_size(T,d,s,xs,i,x,slots,ok),{==},
    I.Both{P.place(~T,~le,~trans,s,xs,n,i,x,R.Existing{remove_last(~T,~le,s,xs,n,ord)},above,below),
      I.Both{root(~T,~le,s,ys,n,top,root_after(~T,~le,s,xs,i,x,top,old,lower)),W.close(~T,~w,s,xs,n,i,x,m,lo,hi,bal)}}}
