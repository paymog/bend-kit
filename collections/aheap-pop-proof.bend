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
import ./aheap-order-proof.bend as R
import ./aheap-lower-proof.bend as D
import ./aheap-move-proof.bend as F
import ./aheap-sink-proof.bend as Sink

def mass_root(~T: Data, ~w: T -> Nat, +s: T, +xs: List<&2,T>, n: Nat) -> N.le(w(M.at(T,s,xs,1n)),S.mass(~T,~w,s,xs,1n+n)):
  match n:
    case 0n:
      N.le_add_right(w(M.at(T,s,xs,1n)),0n)
    case 1n+ +k:
      +m = S.mass(~T,~w,s,xs,1n+k)
      N.le_trans(w(M.at(T,s,xs,1n)),m,S.mass(~T,~w,s,xs,2n+k),mass_root(~T,~w,s,xs,k),N.le_add_left(m,w(M.at(T,s,xs,2n+k))))

def balance(~T: Data, ~w: T -> Nat, +s: T, +xs: List<&2,T>, +n: Nat, +m: Nat, +mass: {S.mass(~T,~w,s,xs,1n+n) == m : Nat}) ->
    {m == Nat.add(w(M.at(T,s,xs,1n)),Nat.sub(m,w(M.at(T,s,xs,1n)))) : Nat}:
  +a = w(M.at(T,s,xs,1n))
  Equal.sym(Nat,Nat.add(a,Nat.sub(m,a)),m,N.add_sub_of_le(a,m,(%mass : N.le(a,_); mass_root(~T,~w,s,xs,n))))

def one(+n: Nat) -> N.lt(n,Nat.add(n,1n)):
  %Equal.sym(Nat,Nat.add(n,1n),1n+n,N.add_comm(n,1n)) : N.lt(n,_)
  N.lt_succ_self(n)

def start(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +m: Nat, +depth: N.lt(d,32n), +fit: N.lt(1n+n,L.pow2(d)), +slots: B.Sized(T,d,xs),
    +ord: H.Order(~T,~le,s,xs,1n+n), +mass: {S.mass(~T,~w,s,xs,1n+n) == m : Nat}) ->
    F.Goal(~T,~le,~w,n,d,s,xs,n,1n,M.at(T,s,xs,1n+n),Nat.sub(m,w(M.at(T,s,xs,1n))),M.at(T,s,xs,1n)):
  match n:
    case 0n:
      +top = M.at(T,s,xs,1n)
      +ys = M.write(T,s,1n,xs,top)
      +same = Equal.trans(Nat,w(top),Nat.add(w(top),0n),m,N.add_zero_sym(w(top)),mass)
      %Equal.sym(Array<T>,A.put(~T,M.build(T,d,s,xs),1n,top),M.build(T,d,s,ys),B.put(~T,d,s,xs,1n,top,depth,fit)) :
        D.Down(~T,~le,~w,d,s,0n,Nat.sub(m,w(top)),top,_)
      H.Packed{d,s,ys,depth,N.lt_trans(0n,1n,L.pow2(d),{==},fit),B.write_size(T,d,s,xs,1n,top,slots,fit),{==},
        I.Both{Unit{},I.Both{Unit{},(%same : {0n == Nat.sub(_,w(top)) : Nat}; Equal.sym(Nat,Nat.sub(w(top),w(top)),0n,N.sub_self(w(top))))}}}
    case 1n+ +k:
      +top = M.at(T,s,xs,1n)
      +x = M.at(T,s,xs,2n+k)
      +bal = balance(~T,~w,s,xs,1n+k,m,mass)
      Sink.walk(~T,~le,~trans,~total,~w,1n+k,d,s,xs,1n+k,1n,x,Nat.sub(m,w(top)),top,depth,fit,slots,{==},N.zero_le(k),one(1n+k),ord,Unit{},
        Equal.trans(Nat,Nat.add(w(top),Nat.sub(m,w(top))),m,S.mass(~T,~w,s,xs,2n+k),Equal.sym(Nat,m,Nat.add(w(top),Nat.sub(m,w(top))),bal),
          Equal.sym(Nat,S.mass(~T,~w,s,xs,2n+k),m,mass)),R.refl(~T,~le,~total,top),{==},
        D.root_le(~T,~le,~trans,~total,2n+k,s,xs,2n+k,2n+k,ord,{==},N.le_refl(2n+k),N.le_refl(2n+k)))

def packed(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +m: Nat, +lo: Maybe<&2,T>, +depth: N.lt(d,32n), +fit: N.lt(n,L.pow2(d)), +slots: B.Sized(T,d,xs),
    +ord: H.Order(~T,~le,s,xs,n), root: H.Root(~T,~le,s,xs,n,lo), +mass: {S.mass(~T,~w,s,xs,n) == m : Nat}) ->
    H.Popped(~T,~le,~w,A.pop(~T,~le,A.AHeap{n,d,L.pow2(d),s,M.build(T,d,s,xs)}),n,m,lo):
  match n:
    case 0n:
      I.Both{{==},H.Packed{d,s,xs,depth,fit,slots,{==},I.Both{ord,I.Both{root,mass}}}}
    case 1n+ +k:
      -a = M.build(T,d,s,xs)
      +c = L.pow2(d)
      +top = M.at(T,s,xs,1n)
      +x = M.at(T,s,xs,1n+k)
      %Equal.sym(Array<T> & T,A.get(~T,a,1n),(a,top),B.get(~T,d,s,xs,1n,depth,N.lt_of_le_of_lt(1n,1n+k,c,N.zero_le(k),fit))) :
        H.Popped(~T,~le,~w,A.pop.top(~T,~le,k,d,c,s,_),1n+k,m,lo)
      %Equal.sym(Array<T> & T,A.get(~T,a,1n+k),(a,x),B.get(~T,d,s,xs,1n+k,depth,fit)) :
        H.Popped(~T,~le,~w,A.pop.last(~T,~le,k,d,c,s,top,_),1n+k,m,lo)
      I.Both{{==},I.Both{root,I.Both{balance(~T,~w,s,xs,k,m,mass),
        (%Equal.sym(Nat,Nat.sub(k,0n),k,N.sub_zero(k)) :
          H.State(~T,~le,~w,A.AHeap{k,d,c,s,A.down(~T,~le,k,A.down.at(~T,~le,Nat.is_lt(k,2n),2n,x,a),1n,k,x)},_,Nat.sub(m,w(top)),Some{top})
         start(~T,~le,~trans,~total,~w,d,s,xs,k,m,depth,fit,slots,ord,mass))}}}

def pop(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    -h: A.AHeap<T>, +n: Nat, +m: Nat, +lo: Maybe<&2,T>, state: H.State(~T,~le,~w,h,n,m,lo)) -> H.Popped(~T,~le,~w,A.pop(~T,~le,h),n,m,lo):
  match state:
    case H.Blank{empty,+zero,none}:
      %Equal.sym(A.AHeap<T>,h,A.AHNil{},empty) : H.Popped(~T,~le,~w,A.pop(~T,~le,_),n,m,lo)
      I.Both{zero,H.Blank{{==},zero,none}}
    case H.Packed{+d,+s,+xs,depth,fit,slots,eq,I.Both{ord,I.Both{root,mass}}}:
      %Equal.sym(A.AHeap<T>,h,A.AHeap{n,d,L.pow2(d),s,M.build(T,d,s,xs)},eq) : H.Popped(~T,~le,~w,A.pop(~T,~le,_),n,m,lo)
      packed(~T,~le,~trans,~total,~w,d,s,xs,n,m,lo,depth,fit,slots,ord,root,mass)
