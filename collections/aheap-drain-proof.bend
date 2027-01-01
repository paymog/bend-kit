import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-inventory-proof.bend as I
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap.bend as A
import ./aheap-model.bend as H
import ./aheap-history.bend as E
import ./aheap-pop-proof.bend as Remove
import ./LAWS.bend as Laws

def size(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, -h: A.AHeap<T>, +n: Nat, +m: Nat, +lo: Maybe<&2,T>,
    st: H.State(~T,~le,~w,h,n,m,lo)) -> {A.size(~T,h) == (h,n) : A.AHeap<T> & Nat}:
  match st:
    case H.Blank{empty,zero,none}:
      %Equal.sym(A.AHeap<T>,h,A.AHNil{},empty) : {A.size(~T,_) == (_,n) : A.AHeap<T> & Nat}
      %Equal.sym(Nat,n,0n,zero) : {A.size(~T,A.AHNil{}) == (A.AHNil{},_) : A.AHeap<T> & Nat}
      {==}
    case H.Packed{+d,+s,+xs,hd,fit,slots,e,valid}:
      %Equal.sym(A.AHeap<T>,h,A.AHeap{n,d,L.pow2(d),s,M.build(T,d,s,xs)},e) : {A.size(~T,_) == (_,n) : A.AHeap<T> & Nat}
      {==}

def empty(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, -h: A.AHeap<T>, +m: Nat, +lo: Maybe<&2,T>,
    st: H.State(~T,~le,~w,h,0n,m,lo)) -> {0n == m : Nat}:
  match st:
    case H.Blank{e,z,none}:
      Equal.sym(Nat,m,0n,none)
    case H.Packed{d,s,xs,hd,fit,slots,e,I.Both{ord,I.Both{root,mass}}}:
      mass

def Below(~T: Data, ~le: T -> T -> Bool, lo: Maybe<&2,T>, xs: List<&2,T>) -> Data:
  match lo:
    case None{}:
      Unit
    case Some{x}:
      O.all_list(T,O.bound(~T,~le,x),xs)

def Extract(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, +xs: List<&2,T>, m: Nat, lo: Maybe<&2,T>) -> Data:
  I.Both<Below(~T,~le,lo,xs),I.Both<O.sorted(~T,~le,xs),{Laws.list_mass(~T,~w,xs) == m : Nat}>>

def below_nil(~T: Data, ~le: T -> T -> Bool, lo: Maybe<&2,T>) -> Below(~T,~le,lo,Nil{}):
  match lo:
    case None{}:
      Unit{}
    case Some{x}:
      Unit{}

def earlier(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), +a: T, +x: T, xs: List<&2,T>,
    +ax: {le(a,x) == True{} : Bool}, all: Below(~T,~le,Some{x},xs)) -> Below(~T,~le,Some{a},xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y,t}:
      I.Both{xy,rest} = all
      I.Both{trans(a,x,y,ax,xy),earlier(~T,~le,~trans,a,x,t,ax,rest)}

def below_cons(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), lo: Maybe<&2,T>, +x: T, +xs: List<&2,T>,
    +low: H.Lower(~T,~le,lo,x), all: Below(~T,~le,Some{x},xs)) -> Below(~T,~le,lo,Con{x,xs}):
  match lo:
    case None{}:
      Unit{}
    case Some{a}:
      I.Both{low,earlier(~T,~le,~trans,a,x,xs,low,all)}

def cons(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~w: T -> Nat, +x: T, +xs: List<&2,T>, +m: Nat, +lo: Maybe<&2,T>,
    low: H.Lower(~T,~le,lo,x), eq: {m == Nat.add(w(x),Nat.sub(m,w(x))) : Nat}, tail: Extract(~T,~le,~w,xs,Nat.sub(m,w(x)),Some{x})) ->
    Extract(~T,~le,~w,Con{x,xs},m,lo):
  I.Both{+all,I.Both{sorted,mass}} = tail
  I.Both{below_cons(~T,~le,~trans,lo,x,xs,low,all),I.Both{I.Both{all,sorted},
    (%Equal.sym(Nat,m,Nat.add(w(x),Nat.sub(m,w(x))),eq) : {Laws.list_mass(~T,~w,Con{x,xs}) == _ : Nat}
     %mass : {Nat.add(w(x),Laws.list_mass(~T,~w,xs)) == Nat.add(w(x),_) : Nat}; {==})}}

def attach(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~w: T -> Nat, +k: Nat, +m: Nat, +lo: Maybe<&2,T>,
    -h: A.AHeap<T>, +x: T, low: H.Lower(~T,~le,lo,x), eq: {m == Nat.add(w(x),Nat.sub(m,w(x))) : Nat},
    st: H.State(~T,~le,~w,h,k,Nat.sub(m,w(x)),Some{x}),
    tail: Extract(~T,~le,~w,A.drain(~T,~le,k,A.pop(~T,~le,h)),Nat.sub(m,w(x)),Some{x})) ->
    Extract(~T,~le,~w,Con{x,A.drain(~T,~le,k,A.pop(~T,~le,h))},m,lo):
  match st:
    case H.Blank{+blank,z,none}:
      %Equal.sym(A.AHeap<T>,h,A.AHNil{},blank) : Extract(~T,~le,~w,Con{x,A.drain(~T,~le,k,A.pop(~T,~le,_))},m,lo)
      cons(~T,~le,~trans,~w,x,A.drain(~T,~le,k,A.pop(~T,~le,A.AHNil{})),m,lo,low,eq,
        (%blank : Extract(~T,~le,~w,A.drain(~T,~le,k,A.pop(~T,~le,_)),Nat.sub(m,w(x)),Some{x}); tail))
    case H.Packed{+d,+s,+xs,hd,fit,slots,+heap,valid}:
      %Equal.sym(A.AHeap<T>,h,A.AHeap{k,d,L.pow2(d),s,M.build(T,d,s,xs)},heap) :
        Extract(~T,~le,~w,Con{x,A.drain(~T,~le,k,A.pop(~T,~le,_))},m,lo)
      cons(~T,~le,~trans,~w,x,A.drain(~T,~le,k,A.pop(~T,~le,A.AHeap{k,d,L.pow2(d),s,M.build(T,d,s,xs)})),m,lo,low,eq,
        (%heap : Extract(~T,~le,~w,A.drain(~T,~le,k,A.pop(~T,~le,_)),Nat.sub(m,w(x)),Some{x}); tail))

def head(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~w: T -> Nat, +k: Nat, +m: Nat, +lo: Maybe<&2,T>,
    r: A.AHeap<T> & Maybe<&2,T>, p: H.Popped(~T,~le,~w,r,1n+k,m,lo),
    next: @h: A.AHeap<T> -> @+x: T -> H.State(~T,~le,~w,h,k,Nat.sub(m,w(x)),Some{x}) ->
      Extract(~T,~le,~w,A.drain(~T,~le,k,A.pop(~T,~le,h)),Nat.sub(m,w(x)),Some{x})) ->
    Extract(~T,~le,~w,A.drain(~T,~le,1n+k,r),m,lo):
  (h,v) = r
  match v:
    case None{}:
      I.Both{zero,st} = p
      Empty.absurd(Extract(~T,~le,~w,Nil{},m,lo),N.lt_zero(0n)((%zero : N.lt(0n,_); {==})))
    case Some{+x}:
      I.Both{pos,I.Both{low,I.Both{eq,st}}} = p
      +ok : H.State(~T,~le,~w,h,k,Nat.sub(m,w(x)),Some{x}) = (%N.sub_zero(k) : H.State(~T,~le,~w,h,_,Nat.sub(m,w(x)),Some{x}); st)
      attach(~T,~le,~trans,~w,k,m,lo,h,x,low,eq,ok,next(h,x,ok))

def drain(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    n: Nat, h: A.AHeap<T>, +m: Nat, +lo: Maybe<&2,T>, +st: H.State(~T,~le,~w,h,n,m,lo)) ->
    Extract(~T,~le,~w,A.drain(~T,~le,n,A.pop(~T,~le,h)),m,lo):
  match n:
    case 0n:
      I.Both{below_nil(~T,~le,lo),I.Both{Unit{},empty(~T,~le,~w,h,m,lo,st)}}
    case 1n+ +k:
      head(~T,~le,~trans,~w,k,m,lo,A.pop(~T,~le,h),Remove.pop(~T,~le,~trans,~total,~w,h,1n+k,m,lo,st),
        rest=>+x=>ok=>drain(~T,~le,~trans,~total,~w,k,rest,Nat.sub(m,w(x)),Some{x},ok))

def output(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, -xs: List<&2,T>, +out: Nat, +m: Nat, +input: Nat,
    sum: {Nat.add(out,m) == input : Nat}, ex: Extract(~T,~le,~w,xs,m,None{})) -> Laws.aheap_output(~T,~le,~w,(xs,out),input):
  I.Both{low,I.Both{sorted,mass}} = ex
  I.Both{sorted,(%Equal.sym(Nat,Laws.list_mass(~T,~w,xs),m,mass) : {Nat.add(out,_) == input : Nat}; sum)}

def finish(~T: Data, ~le: T -> T -> Bool, ~trans: O.Trans(~T,~le), ~total: O.Total(~T,~le), ~w: T -> Nat,
    r: A.AHeap<T> & Nat, +n: Nat, +input: Nat, inv: E.Invariant(~T,~le,~w,r,n,input)) ->
    Laws.aheap_output(~T,~le,~w,E.finish(~T,~le,r),input):
  (h,+out) = r
  E.Account{+m,+st,sum} = inv
  %Equal.sym(A.AHeap<T> & Nat,A.size(~T,h),(h,n),size(~T,~le,~w,h,n,m,None{},st)) :
    Laws.aheap_output(~T,~le,~w,(A.to_list.size(~T,~le,_),out),input)
  output(~T,~le,~w,A.drain(~T,~le,n,A.pop(~T,~le,h)),out,m,input,sum,drain(~T,~le,~trans,~total,~w,n,h,m,None{},st))
