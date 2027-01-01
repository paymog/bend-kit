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
import ./aheap-mass-proof.bend as W
import ./aheap-order-proof.bend as R
import ./aheap-place-proof.bend as P
import ./aheap-lower-proof.bend as D
import ./aheap-child-proof.bend as C

def Goal(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, +p: Nat, +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T, m: Nat, top: T) -> Data:
  +k = Nat.double(i)
  D.Down(~T,~le,~w,d,s,n,m,top,A.down(~T,~le,p,A.down.at(~T,~le,Nat.is_lt(n,k),k,x,M.build(T,d,s,xs)),i,n,x))

def Next(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, +p: Nat, +d: Nat, +s: T, +n: Nat, +x: T, +m: Nat, +top: T) -> Type:
  @+ys: List<&2,T> -> @+j: Nat -> B.Sized(T,d,ys) -> N.lt(0n,j) -> N.le(j,n) -> N.lt(n,Nat.add(p,j)) ->
    H.Order(~T,~le,s,ys,1n+n) -> R.Parent(~T,~le,s,ys,j,x) -> W.Balance(~T,~w,s,ys,n,j,x,m) ->
    {le(top,M.at(T,s,ys,1n)) == True{} : Bool} -> {M.at(T,s,ys,1n+n) == x : T} -> Goal(~T,~le,~w,p,d,s,ys,n,j,x,m,top)

def move(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    +p: Nat, +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +j: Nat, +x: T, +m: Nat, +top: T,
    +depth: N.lt(d,32n), +fit: N.lt(1n+n,L.pow2(d)), +slots: B.Sized(T,d,xs), +lo: N.lt(0n,i), +hi: N.le(i,n), room: N.lt(n,Nat.add(1n+p,i)),
    +ord: H.Order(~T,~le,s,xs,1n+n), bal: W.Balance(~T,~w,s,xs,n,i,x,m), +old: {le(top,M.at(T,s,xs,1n)) == True{} : Bool},
    +last: {M.at(T,s,xs,1n+n) == x : T}, choice: C.Choice(~T,~le,s,xs,n,i,j), +no: {le(x,M.at(T,s,xs,j)) == False{} : Bool},
    next: Next(~T,~le,~w,p,d,s,n,x,m,top)) ->
    D.Down(~T,~le,~w,d,s,n,m,top,A.down(~T,~le,1n+p,(M.build(T,d,s,xs),j,M.at(T,s,xs,j),False{}),i,n,x)):
  I.Both{+lt,I.Both{+upper,I.Both{+par,I.Both{l,r}}}} = choice
  +y = M.at(T,s,xs,j)
  +ys = M.write(T,s,i,xs,y)
  +k = Nat.double(j)
  +jn = C.in_range(~T,~le,~total,s,xs,n,j,x,upper,last,no)
  +il = N.lt_succ_of_le(i,n,hi)
  +ok = N.lt_trans(i,1n+n,L.pow2(d),il,fit)
  +less : {le(M.at(T,s,xs,i),y) == True{} : Bool} = (%par : {le(M.at(T,s,xs,_),y) == True{} : Bool}; R.edge(~T,~le,s,xs,1n+n,j,ord,C.two(i,j,lo,lt),upper))
  +order = P.place(~T,~le,~trans,s,xs,1n+n,i,y,R.Existing{ord},D.parent_old(~T,~le,~trans,s,xs,1n+n,i,y,ord,N.le_of_lt(i,1n+n,il),less),R.Sunk{l,r})
  +low = trans(top,M.at(T,s,xs,1n),y,old,D.root_le(~T,~le,~trans,~total,1n+n,s,xs,1n+n,j,ord,N.lt_trans(0n,i,j,lo,lt),upper,upper))
  %Equal.sym(Array<T>,A.put(~T,M.build(T,d,s,xs),i,y),M.build(T,d,s,ys),B.put(~T,d,s,xs,i,y,depth,ok)) :
    D.Down(~T,~le,~w,d,s,n,m,top,A.down(~T,~le,p,A.down.at(~T,~le,Nat.is_lt(n,k),k,x,_),j,n,x))
  next(ys,j,B.write_size(T,d,s,xs,i,y,slots,ok),N.lt_trans(0n,i,j,lo,lt),jn,C.room(n,p,i,j,lt,room),order,
    D.parent_new(~T,~le,s,xs,i,j,x,y,par,total(x,y,no)),W.move(~T,~w,s,xs,n,i,j,x,m,lo,hi,S.neq.lt(i,j,lt),bal),
    D.root_after(~T,~le,s,xs,i,y,top,old,low),Equal.trans(T,M.at(T,s,ys,1n+n),M.at(T,s,xs,1n+n),x,S.other(T,s,xs,i,1n+n,y,S.neq.lt(i,1n+n,il)),last))

def bounds(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +j: Nat, +x: T,
    choice: C.Choice(~T,~le,s,xs,n,i,j), +yes: {le(x,M.at(T,s,xs,j)) == True{} : Bool}) -> R.Children(~T,~le,s,xs,n,i,x):
  I.Both{lt,I.Both{upper,I.Both{par,I.Both{l,r}}}} = choice
  +k = Nat.double(i)
  +y = M.at(T,s,xs,j)
  R.Sunk{trans(x,y,M.at(T,s,xs,k),yes,l),trans(x,y,M.at(T,s,xs,1n+k),yes,r)}
