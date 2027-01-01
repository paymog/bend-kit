import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap.bend as A
import ./aheap-array-proof.bend as B
import ./aheap-model.bend as H
import ./aheap-mass-proof.bend as W
import ./aheap-order-proof.bend as R
import ./aheap-lower-proof.bend as D
import ./aheap-child-proof.bend as C
import ./aheap-move-proof.bend as F

def branch(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    +p: Nat, +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T, +m: Nat, +top: T,
    +depth: N.lt(d,32n), +fit: N.lt(1n+n,L.pow2(d)), +slots: B.Sized(T,d,xs), +lo: N.lt(0n,i), +hi: N.le(i,n), room: N.lt(n,Nat.add(1n+p,i)),
    +ord: H.Order(~T,~le,s,xs,1n+n), +above: R.Parent(~T,~le,s,xs,i,x), +bal: W.Balance(~T,~w,s,xs,n,i,x,m), +old: {le(top,M.at(T,s,xs,1n)) == True{} : Bool},
    +last: {M.at(T,s,xs,1n+n) == x : T}, +low: {le(top,x) == True{} : Bool}, +children: N.le(Nat.double(i),n),
    next: F.Next(~T,~le,~w,p,d,s,n,x,m,top)) ->
    D.Down(~T,~le,~w,d,s,n,m,top,A.down(~T,~le,1n+p,A.down.at(~T,~le,False{},Nat.double(i),x,M.build(T,d,s,xs)),i,n,x)):
  +k = Nat.double(i)
  +b = C.smaller(~T,~le,s,xs,k)
  +j = C.index(k,b)
  +y = M.at(T,s,xs,j)
  +ch = C.choose(~T,~le,~total,s,xs,n,i,b,lo,children,{==})
  +read = C.read(~T,~le,d,s,xs,k,x,depth,N.lt_of_le_of_lt(1n+k,1n+n,L.pow2(d),children,fit))
  %Equal.sym(Array<T> & Nat & T & Bool,A.down.at(~T,~le,False{},k,x,M.build(T,d,s,xs)),(M.build(T,d,s,xs),j,y,le(x,y)),read) :
    D.Down(~T,~le,~w,d,s,n,m,top,A.down(~T,~le,1n+p,_,i,n,x))
  O.split(stop=>D.Down(~T,~le,~w,d,s,n,m,top,A.down(~T,~le,1n+p,(M.build(T,d,s,xs),j,y,stop),i,n,x)),le(x,y),
    yes=>D.close(~T,~le,~trans,~w,d,s,xs,n,i,x,m,top,depth,N.lt_trans(n,1n+n,L.pow2(d),N.lt_succ_self(n),fit),slots,lo,hi,ord,above,
      F.bounds(~T,~le,~trans,s,xs,n,i,j,x,ch,yes),bal,old,low),
    no=>F.move(~T,~le,~trans,~total,~w,p,d,s,xs,n,i,j,x,m,top,depth,fit,slots,lo,hi,room,ord,bal,old,last,ch,no,next))

def walk(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    fuel: Nat, +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T, +m: Nat, +top: T,
    +depth: N.lt(d,32n), +fit: N.lt(1n+n,L.pow2(d)), +slots: B.Sized(T,d,xs), +lo: N.lt(0n,i), +hi: N.le(i,n), +room: N.lt(n,Nat.add(fuel,i)),
    +ord: H.Order(~T,~le,s,xs,1n+n), +above: R.Parent(~T,~le,s,xs,i,x), +bal: W.Balance(~T,~w,s,xs,n,i,x,m), +old: {le(top,M.at(T,s,xs,1n)) == True{} : Bool},
    +last: {M.at(T,s,xs,1n+n) == x : T}, +low: {le(top,x) == True{} : Bool}) -> F.Goal(~T,~le,~w,fuel,d,s,xs,n,i,x,m,top):
  match fuel:
    case 0n:
      Empty.absurd(F.Goal(~T,~le,~w,0n,d,s,xs,n,i,x,m,top),N.lt_irrefl(n)(N.lt_of_lt_of_le(n,i,n,room,hi)))
    case 1n+ +p:
      +k = Nat.double(i)
      O.split(leaf=>D.Down(~T,~le,~w,d,s,n,m,top,A.down(~T,~le,1n+p,A.down.at(~T,~le,leaf,k,x,M.build(T,d,s,xs)),i,n,x)),Nat.is_lt(n,k),
        yes=>D.close(~T,~le,~trans,~w,d,s,xs,n,i,x,m,top,depth,N.lt_trans(n,1n+n,L.pow2(d),N.lt_succ_self(n),fit),slots,lo,hi,ord,above,R.Leaf{yes},bal,old,low),
        no=>branch(~T,~le,~trans,~total,~w,p,d,s,xs,n,i,x,m,top,depth,fit,slots,lo,hi,room,ord,above,bal,old,last,low,N.le_of_not_lt(n,k,no),
          +ys=>+j=>sz=>pos=>upper=>enough=>order=>parent=>mass=>root=>end=>
            walk(~T,~le,~trans,~total,~w,p,d,s,ys,n,j,x,m,top,depth,fit,sz,pos,upper,enough,order,parent,mass,root,end,low)))
