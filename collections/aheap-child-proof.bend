import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-inventory-proof.bend as I
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap.bend as A
import ./aheap-array-proof.bend as B
import ./aheap-index-proof.bend as J
import ./aheap-mass-proof.bend as W
import ./aheap-order-proof.bend as R

def smaller(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +k: Nat) -> Bool:
  le(M.at(T,s,xs,k),M.at(T,s,xs,1n+k))

def index(+k: Nat, b: Bool) -> Nat:
  Bool.pick(Nat,b,k,1n+k)

def value(~T: Data, +s: T, +xs: List<&2,T>, +k: Nat, b: Bool) ->
    {Bool.pick(T,b,M.at(T,s,xs,k),M.at(T,s,xs,1n+k)) == M.at(T,s,xs,index(k,b)) : T}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Choice(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +j: Nat) -> Data:
  +y = M.at(T,s,xs,j)
  +k = Nat.double(i)
  I.Both<N.lt(i,j), I.Both<N.le(j,1n+n), I.Both<{Nat.div(j,2n) == i : Nat},
    I.Both<{le(y,M.at(T,s,xs,k)) == True{} : Bool},{le(y,M.at(T,s,xs,1n+k)) == True{} : Bool}>>>>

def choose(~T: Data, ~le: T -> T -> Bool, ~total: O.Total(~T,~le), +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat,
    b: Bool, lo: N.lt(0n,i), hi: N.le(Nat.double(i),n), eq: {smaller(~T,~le,s,xs,Nat.double(i)) == b : Bool}) ->
    Choice(~T,~le,s,xs,n,i,index(Nat.double(i),b)):
  match b:
    case True{}:
      +k = Nat.double(i)
      I.Both{J.smaller(i,lo),I.Both{N.le_trans(k,n,1n+n,hi,N.le_succ(n)),I.Both{J.left(i),I.Both{R.refl(~T,~le,~total,M.at(T,s,xs,k)),eq}}}}
    case False{}:
      +k = Nat.double(i)
      +x = M.at(T,s,xs,1n+k)
      I.Both{N.lt_trans(i,k,1n+k,J.smaller(i,lo),N.lt_succ_self(k)),I.Both{hi,I.Both{J.right(i),
        I.Both{total(M.at(T,s,xs,k),x,eq),R.refl(~T,~le,~total,x)}}}}

def two(+i: Nat, +j: Nat, lo: N.lt(0n,i), lt: N.lt(i,j)) -> N.le(2n,j):
  N.succ_le_of_lt(1n,j,N.lt_of_le_of_lt(1n,i,j,N.succ_le_of_lt(0n,i,lo),lt))

def in_range(~T: Data, ~le: T -> T -> Bool, ~total: O.Total(~T,~le), +s: T, +xs: List<&2,T>, +n: Nat, +j: Nat, +x: T,
    hi: N.le(j,1n+n), last: {M.at(T,s,xs,1n+n) == x : T}, no: {le(x,M.at(T,s,xs,j)) == False{} : Bool}) -> N.le(j,n):
  W.split(N.le(j,n),Nat.is_eq(1n+n,j),
    +e=>Empty.absurd(N.le(j,n),N.lt_zero(0n)(Equal.trans(Bool,False{},le(x,M.at(T,s,xs,j)),True{},Equal.sym(Bool,le(x,M.at(T,s,xs,j)),False{},no),
      (%N.eq_of_is_eq(1n+n,j,e) : {le(x,M.at(T,s,xs,_)) == True{} : Bool}
       %Equal.sym(T,M.at(T,s,xs,1n+n),x,last) : {le(x,_) == True{} : Bool}; R.refl(~T,~le,~total,x))))),
    +e=>N.le_of_lt_succ(j,n,R.strict(j,1n+n,hi,e)))

def room(+n: Nat, +p: Nat, +i: Nat, +j: Nat, lt: N.lt(i,j), h: N.lt(n,Nat.add(1n+p,i))) -> N.lt(n,Nat.add(p,j)):
  N.lt_of_lt_of_le(n,1n+Nat.add(p,i),Nat.add(p,j),h,
    (%N.add_succ(p,i) : N.le(_,Nat.add(p,j)); N.add_le_add_left(1n+i,j,p,N.succ_le_of_lt(i,j,lt))))

def read(~T: Data, ~le: T -> T -> Bool, +d: Nat, +s: T, +xs: List<&2,T>, +k: Nat, +x: T,
    +depth: N.lt(d,32n), +hi: N.lt(1n+k,L.pow2(d))) ->
    {A.down.at(~T,~le,False{},k,x,M.build(T,d,s,xs)) ==
      (M.build(T,d,s,xs),index(k,smaller(~T,~le,s,xs,k)),M.at(T,s,xs,index(k,smaller(~T,~le,s,xs,k))),le(x,M.at(T,s,xs,index(k,smaller(~T,~le,s,xs,k))))) : Array<T> & Nat & T & Bool}:
  +b = smaller(~T,~le,s,xs,k)
  +j = index(k,b)
  +l = M.at(T,s,xs,k)
  +r = M.at(T,s,xs,1n+k)
  +y = M.at(T,s,xs,j)
  -a = M.build(T,d,s,xs)
  %Equal.sym(Array<T> & T,A.get(~T,a,k),(a,l),B.get(~T,d,s,xs,k,depth,N.lt_trans(k,1n+k,L.pow2(d),N.lt_succ_self(k),hi))) :
    {A.down.left(~T,~le,k,x,_) == (a,j,y,le(x,y)) : Array<T> & Nat & T & Bool}
  %Equal.sym(Array<T> & T,A.get(~T,a,1n+k),(a,r),B.get(~T,d,s,xs,1n+k,depth,hi)) :
    {A.down.right(~T,~le,k,x,l,_) == (a,j,y,le(x,y)) : Array<T> & Nat & T & Bool}
  %value(~T,s,xs,k,b) : {A.down.right(~T,~le,k,x,l,(a,r)) == (a,j,_,le(x,_)) : Array<T> & Nat & T & Bool}
  {==}
