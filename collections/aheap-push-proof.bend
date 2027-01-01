import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap.bend as A
import ./aheap-array-proof.bend as B
import ./aheap-slots-proof.bend as S
import ./aheap-index-proof.bend as J
import ./aheap-mass-proof.bend as W
import ./aheap-order-proof.bend as R
import ./aheap-place-proof.bend as P
import ./aheap-rise-proof.bend as U

def walk(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    fuel: Nat, +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +i: Nat, +x: T, +m: Nat,
    +depth: N.lt(d,32n), +fit: N.lt(n,L.pow2(d)), +slots: B.Sized(T,d,xs), +lo: N.lt(0n,i), +hi: N.le(i,n), +room: N.le(i,fuel),
    +before: R.Before(~T,~le,s,xs,n,i), +below: R.Children(~T,~le,s,xs,n,i,x), +bal: W.Balance(~T,~w,s,xs,n,i,x,m)) ->
    U.Up(~T,~le,~w,d,s,n,m,A.up(~T,~le,fuel,A.up.at(~T,~le,x,M.build(T,d,s,xs),i),x)):
  match fuel:
    case 0n:
      Empty.absurd(U.Up(~T,~le,~w,d,s,n,m,A.up(~T,~le,0n,A.up.at(~T,~le,x,M.build(T,d,s,xs),i),x)),
        N.lt_zero(0n)(N.lt_of_lt_of_le(0n,i,0n,lo,room)))
    case 1n+ +p:
      +j = Nat.div(i,2n)
      +y = M.at(T,s,xs,j)
      +ys = M.write(T,s,i,xs,y)
      +ok = N.lt_of_le_of_lt(i,n,L.pow2(d),hi,fit)
      +read = B.get(~T,d,s,xs,j,depth,N.lt_of_le_of_lt(j,i,L.pow2(d),N.div_le_self(i,2n),ok))
      %Equal.sym(Array<T> & T,A.get(~T,M.build(T,d,s,xs),j),(M.build(T,d,s,xs),y),read) :
        U.Up(~T,~le,~w,d,s,n,m,A.up(~T,~le,1n+p,A.up.look(~T,~le,i,x,_),x))
      O.split(b=>U.Up(~T,~le,~w,d,s,n,m,A.up(~T,~le,1n+p,(M.build(T,d,s,xs),i,y,b),x)), U.Ready(~T,~le,s,xs,i,x),
        yes=>U.close(~T,~le,~trans,~w,d,s,xs,n,i,x,m,depth,fit,slots,lo,hi,before,U.stopped(~T,~le,s,xs,i,x,yes),below,bal),
        no=>(+e = no
          +two = U.continuing(~T,~le,s,xs,i,x,lo,e)
          +lt = J.parent_lt(i,two)
          +ne = S.neq.gt(i,j,lt)
          +ord = P.place(~T,~le,~trans,s,xs,n,i,y,before,U.parent_self(~T,~le,~total,s,xs,i),U.parent_kids(~T,~le,s,xs,n,i,two,hi,before))
          +small = U.smaller(~T,~le,~total,s,xs,i,x,two,e)
          %Equal.sym(Array<T>,A.put(~T,M.build(T,d,s,xs),i,y),M.build(T,d,s,ys),B.put(~T,d,s,xs,i,y,depth,ok)) :
            U.Up(~T,~le,~w,d,s,n,m,A.up(~T,~le,p,A.up.at(~T,~le,x,_,j),x))
          walk(~T,~le,~trans,~total,~w,p,d,s,ys,n,j,x,m,depth,fit,B.write_size(T,d,s,xs,i,y,slots,ok),J.parent_pos(i,two),
            N.le_trans(j,i,n,N.le_of_lt(j,i,lt),hi),N.le_of_lt_succ(j,p,N.lt_of_lt_of_le(j,i,1n+p,lt,room)),R.Existing{ord},
            R.Raised{(%Equal.sym(T,M.at(T,s,ys,j),y,S.other(T,s,xs,i,j,y,ne)) : {le(x,_) == True{} : Bool}; small)},
            W.move(~T,~w,s,xs,n,i,j,x,m,lo,hi,ne,bal))))
