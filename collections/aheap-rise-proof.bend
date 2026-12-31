import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-inventory-proof.bend as I
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap.bend as A
import ./aheap-array-proof.bend as B
import ./aheap-model.bend as H
import ./aheap-index-proof.bend as J
import ./aheap-mass-proof.bend as W
import ./aheap-order-proof.bend as R
import ./aheap-place-proof.bend as P

def Ready(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +i: Nat, +x: T) -> Bool:
  Bool.or(Nat.is_eq(i,1n),le(M.at(T,s,xs,Nat.div(i,2n)),x))

def stopped(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +i: Nat, +x: T,
    h: {Ready(~T,~le,s,xs,i,x) == True{} : Bool}) -> R.Parent(~T,~le,s,xs,i,x):
  match i:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n+k:
      h

def continuing(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +i: Nat, +x: T,
    lo: N.lt(0n,i), h: {Ready(~T,~le,s,xs,i,x) == False{} : Bool}) -> N.le(2n,i):
  match i:
    case 0n:
      lo
    case 1n:
      Equal.sym(Bool,True{},False{},h)
    case 2n+k:
      N.zero_le(k)

def smaller(~T: Data, ~le: T -> T -> Bool, ~total: O.Total(~T,~le), +s: T, +xs: List<&2,T>, +i: Nat, +x: T,
    lo: N.le(2n,i), h: {Ready(~T,~le,s,xs,i,x) == False{} : Bool}) -> {le(x,M.at(T,s,xs,Nat.div(i,2n))) == True{} : Bool}:
  match i:
    case 0n:
      Empty.absurd({le(x,M.at(T,s,xs,0n)) == True{} : Bool},N.lt_zero(0n)(lo))
    case 1n:
      Empty.absurd({le(x,M.at(T,s,xs,0n)) == True{} : Bool},N.lt_zero(0n)(lo))
    case 2n+ +k:
      total(M.at(T,s,xs,Nat.div(2n+k,2n)),x,h)

def parent_self(~T: Data, ~le: T -> T -> Bool, ~total: O.Total(~T,~le), +s: T, +xs: List<&2,T>, +i: Nat) ->
    R.Parent(~T,~le,s,xs,i,M.at(T,s,xs,Nat.div(i,2n))):
  match i:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n+k:
      R.refl(~T,~le,~total,M.at(T,s,xs,Nat.div(2n+k,2n)))

def parent_kids(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat,
    lo: N.le(2n,i), hi: N.le(i,n), before: R.Before(~T,~le,s,xs,n,i)) -> R.Children(~T,~le,s,xs,n,i,M.at(T,s,xs,Nat.div(i,2n))):
  match before:
    case R.Existing{ord}:
      R.Raised{R.edge(~T,~le,s,xs,n,i,ord,lo,hi)}
    case R.Fresh{eq,ord}:
      R.Leaf{(%eq : N.lt(_,Nat.double(i)); J.smaller(i,N.lt_of_succ_le(0n,i,N.le_trans(1n,2n,i,{==},lo))))}

def Up(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, +d: Nat, +s: T, +n: Nat, m: Nat, -a: Array<T>) -> Data:
  H.State(~T,~le,~w,A.AHeap{n,d,L.pow2(d),s,a},n,m,None{})

def no_lower(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, n: Nat) -> H.Root(~T,~le,s,xs,n,None{}):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Unit{}

def close(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~w: T -> Nat, +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T, +m: Nat,
    +depth: N.lt(d,32n), +fit: N.lt(n,L.pow2(d)), slots: B.Sized(T,d,xs), +lo: N.lt(0n,i), +hi: N.le(i,n),
    before: R.Before(~T,~le,s,xs,n,i), above: R.Parent(~T,~le,s,xs,i,x), below: R.Children(~T,~le,s,xs,n,i,x), bal: W.Balance(~T,~w,s,xs,n,i,x,m)) ->
    Up(~T,~le,~w,d,s,n,m,A.put(~T,M.build(T,d,s,xs),i,x)):
  +ys = M.write(T,s,i,xs,x)
  +ok = N.lt_of_le_of_lt(i,n,L.pow2(d),hi,fit)
  %Equal.sym(Array<T>,A.put(~T,M.build(T,d,s,xs),i,x),M.build(T,d,s,ys),B.put(~T,d,s,xs,i,x,depth,ok)) : Up(~T,~le,~w,d,s,n,m,_)
  H.Packed{d,s,ys,depth,fit,B.write_size(T,d,s,xs,i,x,slots,ok),{==},I.Both{P.place(~T,~le,~trans,s,xs,n,i,x,before,above,below),
    I.Both{no_lower(~T,~le,s,ys,n),W.close(~T,~w,s,xs,n,i,x,m,lo,hi,bal)}}}
