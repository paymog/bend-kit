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
import ./aheap-rise-proof.bend as U
import ./aheap-push-proof.bend as Rise

def start(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +x: T, +m: Nat, +depth: N.lt(d,32n), +fit: N.lt(1n+n,L.pow2(d)),
    slots: B.Sized(T,d,xs), ord: H.Order(~T,~le,s,xs,n), mass: {S.mass(~T,~w,s,xs,n) == m : Nat}) ->
    U.Up(~T,~le,~w,d,s,1n+n,Nat.add(w(x),m),A.rise(~T,~le,M.build(T,d,s,xs),1n+n,x)):
  +i : Nat = 1n+n
  +a = w(M.at(T,s,xs,i))
  Rise.walk(~T,~le,~trans,~total,~w,i,d,s,xs,i,i,x,Nat.add(w(x),m),depth,fit,slots,{==},N.le_refl(i),N.le_refl(i),
    R.Fresh{{==},ord},R.Leaf{J.smaller(i,{==})},
    (%mass : {Nat.add(a,Nat.add(w(x),_)) == Nat.add(w(x),S.mass(~T,~w,s,xs,i)) : Nat}; W.swap(a,w(x),S.mass(~T,~w,s,xs,n))))

def depth_ok(+d: Nat, +i: Nat, +bound: N.lt(i,L.pow2(31n)), eq: {i == L.pow2(d) : Nat}) -> N.lt(d,31n):
  W.split(N.lt(d,31n),Nat.is_lt(d,31n),+yes=>yes,+no=>
    Empty.absurd(N.lt(d,31n),N.lt_irrefl(i)(N.lt_of_lt_of_le(i,L.pow2(31n),i,bound,
      (%Equal.sym(Nat,i,L.pow2(d),eq) : N.le(L.pow2(31n),_); B.pow_le(31n,d,N.le_of_not_lt(d,31n,no)))))))

def grown(+i: Nat, +cap: Nat, +pos: N.lt(0n,i), eq: {i == cap : Nat}) -> N.lt(i,Nat.double(cap)):
  %eq : N.lt(i,Nat.double(_))
  J.smaller(i,pos)

def push_nonempty(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    +d: Nat, +s: T, +xs: List<&2,T>, +n: Nat, +x: T, +m: Nat, +depth: N.lt(d,32n), +fit: N.lt(n,L.pow2(d)),
    +slots: B.Sized(T,d,xs), +ord: H.Order(~T,~le,s,xs,n), +mass: {S.mass(~T,~w,s,xs,n) == m : Nat}, +bound: N.lt(1n+n,L.pow2(31n))) ->
    H.State(~T,~le,~w,A.push(~T,~le,A.AHeap{n,d,L.pow2(d),s,M.build(T,d,s,xs)},x),1n+n,Nat.add(w(x),m),None{}):
  +i : Nat = 1n+n
  +c = L.pow2(d)
  O.split(b=>H.State(~T,~le,~w,A.push.if(~T,~le,b,i,x,M.build(T,d,s,xs),d,c,s),i,Nat.add(w(x),m),None{}),Nat.is_eq(i,c),
    e=>(+eq = N.eq_of_is_eq(i,c,e)
      %Equal.sym(Array<T>,ANode{M.build(T,d,s,xs),Array.new(T,d,s)},M.build(T,1n+d,s,xs),B.grow(~T,d,s,xs,slots)) :
        U.Up(~T,~le,~w,1n+d,s,i,Nat.add(w(x),m),A.rise(~T,~le,_,i,x))
      start(~T,~le,~trans,~total,~w,1n+d,s,xs,n,x,m,depth_ok(d,i,bound,eq),grown(i,c,{==},eq),B.grow_size(T,d,xs,slots),ord,mass)),
    e=>start(~T,~le,~trans,~total,~w,d,s,xs,n,x,m,depth,R.strict(i,c,N.succ_le_of_lt(n,c,fit),
      Equal.trans(Bool,Nat.is_eq(c,i),Nat.is_eq(i,c),False{},N.is_eq_comm(c,i),e)),slots,ord,mass))

def push(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    -h: A.AHeap<T>, +n: Nat, +m: Nat, +lo: Maybe<&2,T>, +x: T, state: H.State(~T,~le,~w,h,n,m,lo), bound: N.lt(1n+n,L.pow2(31n))) ->
    H.State(~T,~le,~w,A.push(~T,~le,h,x),1n+n,Nat.add(w(x),m),None{}):
  match state:
    case H.Blank{empty,zero,none}:
      %Equal.sym(A.AHeap<T>,h,A.AHNil{},empty) : H.State(~T,~le,~w,A.push(~T,~le,_,x),1n+n,Nat.add(w(x),m),None{})
      %Equal.sym(Nat,n,0n,zero) : H.State(~T,~le,~w,A.push(~T,~le,A.AHNil{},x),1n+_,Nat.add(w(x),m),None{})
      %Equal.sym(Nat,m,0n,none) : H.State(~T,~le,~w,A.push(~T,~le,A.AHNil{},x),1n,Nat.add(w(x),_),None{})
      H.Packed{1n,x,Nil{},{==},{==},{==},{==},I.Both{I.Both{Unit{},Unit{}},I.Both{Unit{},{==}}}}
    case H.Packed{+d,+s,+xs,depth,fit,slots,eq,I.Both{ord,I.Both{root,mass}}}:
      %Equal.sym(A.AHeap<T>,h,A.AHeap{n,d,L.pow2(d),s,M.build(T,d,s,xs)},eq) : H.State(~T,~le,~w,A.push(~T,~le,_,x),1n+n,Nat.add(w(x),m),None{})
      push_nonempty(~T,~le,~trans,~total,~w,d,s,xs,n,x,m,depth,fit,slots,ord,mass,bound)
