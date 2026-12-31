import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-inventory-proof.bend as I
import ./heap-order-proof.bend as O
import ./aheap.bend as A
import ./aheap-model.bend as H
import ./aheap-history.bend as E
import ./aheap-insert-proof.bend as Insert
import ./aheap-pop-proof.bend as Remove
import ./aheap-mass-proof.bend as W
import ./aheap-rise-proof.bend as U

def forget(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, -h: A.AHeap<T>, +n: Nat, +m: Nat, +lo: Maybe<&2,T>,
    st: H.State(~T,~le,~w,h,n,m,lo)) -> H.State(~T,~le,~w,h,n,m,None{}):
  match st:
    case H.Blank{empty,zero,none}:
      H.Blank{empty,zero,none}
    case H.Packed{d,+s,+xs,hd,fit,slots,e,I.Both{ord,I.Both{low,mass}}}:
      H.Packed{d,s,xs,hd,fit,slots,e,I.Both{ord,I.Both{U.no_lower(~T,~le,s,xs,n),mass}}}

def take(+out: Nat, +m: Nat, +total: Nat, +x: Nat, eq: {m == Nat.add(x,Nat.sub(m,x)) : Nat}, sum: {Nat.add(out,m) == total : Nat}) ->
    {Nat.add(Nat.add(x,out),Nat.sub(m,x)) == total : Nat}:
  +r = Nat.sub(m,x)
  %Equal.sym(Nat,Nat.add(Nat.add(x,out),r),Nat.add(x,Nat.add(out,r)),N.add_assoc(x,out,r)) : {_ == total : Nat}
  %Equal.sym(Nat,Nat.add(x,Nat.add(out,r)),Nat.add(out,Nat.add(x,r)),W.swap(x,out,r)) : {_ == total : Nat}
  %eq : {Nat.add(out,_) == total : Nat}
  sum

def popped(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, r: A.AHeap<T> & Maybe<&2,T>, +n: Nat, +m: Nat, +out: Nat, +total: Nat,
    sum: {Nat.add(out,m) == total : Nat}, p: H.Popped(~T,~le,~w,r,n,m,None{})) ->
    E.Invariant(~T,~le,~w,E.record(~T,~w,out,r),Nat.sub(n,1n),total):
  (h,v) = r
  match v:
    case None{}:
      I.Both{+zero,st} = p
      E.Account{m,(%Equal.sym(Nat,n,0n,zero) : H.State(~T,~le,~w,h,Nat.sub(_,1n),m,None{})
        %zero : H.State(~T,~le,~w,h,_,m,None{}); st),sum}
    case Some{+x}:
      I.Both{pos,I.Both{low,I.Both{eq,st}}} = p
      E.Account{Nat.sub(m,w(x)),forget(~T,~le,~w,h,Nat.sub(n,1n),Nat.sub(m,w(x)),Some{x},st),take(out,m,total,w(x),eq,sum)}

def drop(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    r: A.AHeap<T> & Nat, +n: Nat, +a: Nat, inv: E.Invariant(~T,~le,~w,r,n,a)) ->
    E.Invariant(~T,~le,~w,E.step(~T,~le,~w,None{},r),Nat.sub(n,1n),a):
  (h,+out) = r
  E.Account{+m,st,sum} = inv
  popped(~T,~le,~w,A.pop(~T,~le,h),n,m,out,a,sum,Remove.pop(~T,~le,~trans,~total,~w,h,n,m,None{},st))

def add(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    r: A.AHeap<T> & Nat, +n: Nat, +a: Nat, +x: T, ok: N.lt(1n+n,L.pow2(31n)), inv: E.Invariant(~T,~le,~w,r,n,a)) ->
    E.Invariant(~T,~le,~w,E.step(~T,~le,~w,Some{x},r),1n+n,Nat.add(w(x),a)):
  (h,+out) = r
  E.Account{+m,st,sum} = inv
  E.Account{Nat.add(w(x),m),Insert.push(~T,~le,~trans,~total,~w,h,n,m,None{},x,st,ok),
    (%sum : {Nat.add(out,Nat.add(w(x),m)) == Nat.add(w(x),_) : Nat}; W.swap(out,w(x),m))}

def trace(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    ops: List<&2,Maybe<&2,T>>, fits: E.Fits(T,ops)) -> E.Invariant(~T,~le,~w,E.run(~T,~le,~w,ops),E.count(T,ops),E.pushed(~T,~w,ops)):
  match ops:
    case Nil{}:
      E.Account{0n,H.Blank{{==},{==},{==}},{==}}
    case Con{None{},+t}:
      drop(~T,~le,~trans,~total,~w,E.run(~T,~le,~w,t),E.count(T,t),E.pushed(~T,~w,t),trace(~T,~le,~trans,~total,~w,t,fits))
    case Con{Some{x},+t}:
      I.Both{ok,rest} = fits
      add(~T,~le,~trans,~total,~w,E.run(~T,~le,~w,t),E.count(T,t),E.pushed(~T,~w,t),x,ok,trace(~T,~le,~trans,~total,~w,t,rest))
