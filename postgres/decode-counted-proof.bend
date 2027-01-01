import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as R
import ./encode-lanes-proof.bend as E
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Items<-A: Type,-item: C.Cur -> C.Cur & A,-lim: Nat> is Type:
  NoItems{}
  ItemThen{p: String,q: String,k: Nat,x: A,
    step: @+len: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+end: U32 -> @+ok: Bool -> @+r: String -> K.Store<len,t,lim> -> K.Span<len,t,i,end,p ++ r> ->
      D.Read<A,len,t,end,ok,item(K.cur(len,t,i,end,ok)),x,r>,
    rest: Items<A,item,lim>}

def count(-A: Type,-item: C.Cur -> C.Cur & A,+lim: Nat,xs: Items<A,item,lim>) -> Nat:
  match xs:
    case NoItems{}: 0n
    case ItemThen{_,_,k,_,_,_}: 1n+k

def text(-A: Type,-item: C.Cur -> C.Cur & A,+lim: Nat,xs: Items<A,item,lim>) -> String:
  match xs:
    case NoItems{}: SNil{}
    case ItemThen{p,q,_,_,_,_}: p ++ q

def linked(-A: Type,-item: C.Cur -> C.Cur & A,+lim: Nat,xs: Items<A,item,lim>) -> Type:
  match xs:
    case NoItems{}: Unit
    case ItemThen{_,q,k,_,_,ys}: {q == text(A,item,lim,ys) : String} & {k == count(A,item,lim,ys) : Nat} & linked(A,item,lim,ys)

def values(-A: Type,-item: C.Cur -> C.Cur & A,+lim: Nat,xs: Items<A,item,lim>) -> List<&1,A>:
  match xs:
    case NoItems{}: Nil{}
    case ItemThen{_,_,_,x,_,ys}: Con{x,values(A,item,lim,ys)}

def at_tail(-A: Type,+len: U32,+t: T.Tree<U32>,+end: U32,+ok: Bool,-r: C.Cur & A,-x: A,-a: String,-b: String,
  e: {a == b : String},p: D.Read<A,len,t,end,ok,r,x,a>) -> D.Read<A,len,t,end,ok,r,x,b>:
  %e : D.Read<A,len,t,end,ok,r,x,_>
  p

def many(~A: Type,~item: C.Cur -> C.Cur & A,+len: U32,+t: T.Tree<U32>,+end: U32,+ok: Bool,+lim: Nat,+s: String,
  +store: K.Store<len,t,lim>,xs: Items<A,item,lim>,-acc: List<&1,A>,-r: C.Cur & A,-x: A,
  read: D.Read<A,len,t,end,ok,r,x,text(A,item,lim,xs) ++ s>,valid: linked(A,item,lim,xs)) ->
  D.Read<List<&1,A>,len,t,end,ok,C.many(~A,~item,count(A,item,lim,xs),r,acc),List.reverse.go(&1,A,acc,Con{x,values(A,item,lim,xs)}),s>:
  match xs:
    case NoItems{}:
      D.Read{+j,eq,span} = read
      %Equal.sym(C.Cur & A,r,(K.cur(len,t,j,end,ok),x),eq) :
        D.Read<List<&1,A>,len,t,end,ok,C.many(~A,~item,0n,_,acc),List.reverse(&1,A,Con{x,acc}),s>
      D.returned(List<&1,A>,len,t,j,end,ok,List.reverse(&1,A,Con{x,acc}),s,span)
    case ItemThen{+p,+q,+k,y,step,ys}:
      D.Read{+j,eq,span} = read
      (link,(nc,rest)) = valid
      %Equal.sym(C.Cur & A,r,(K.cur(len,t,j,end,ok),x),eq) :
        D.Read<List<&1,A>,len,t,end,ok,C.many(~A,~item,1n+k,_,acc),List.reverse.go(&1,A,acc,Con{x,Con{y,values(A,item,lim,ys)}}),s>
      %Equal.sym(Nat,k,count(A,item,lim,ys),nc) :
        D.Read<List<&1,A>,len,t,end,ok,C.many(~A,~item,1n+_,(K.cur(len,t,j,end,ok),x),acc),List.reverse.go(&1,A,acc,Con{x,Con{y,values(A,item,lim,ys)}}),s>
      many(~A,~item,len,t,end,ok,lim,s,store,ys,Con{x,acc},item(K.cur(len,t,j,end,ok)),y,
        at_tail(A,len,t,end,ok,item(K.cur(len,t,j,end,ok)),y,q ++ s,text(A,item,lim,ys) ++ s,
          Equal.cong(String,String,z => z ++ s,q,text(A,item,lim,ys),link),
          step(len,t,j,end,ok,q ++ s,store,D.transport(len,t,j,end,(p ++ q) ++ s,p ++ (q ++ s),P.append_assoc(p,q,s),span))),rest)

def nonempty(~A: Type,~item: C.Cur -> C.Cur & A,+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+lim: Nat,+s: String,
  +store: K.Store<len,t,lim>,+n: U32,+p: String,+q: String,-x: A,ys: Items<A,item,lim>,
  step: @+l: U32 -> @+u: T.Tree<U32> -> @+at: U32 -> @+e: U32 -> @+o: Bool -> @+r: String -> K.Store<l,u,lim> -> K.Span<l,u,at,e,p ++ r> ->
    D.Read<A,l,u,e,o,item(K.cur(l,u,at,e,o)),x,r>,
  link: {q == text(A,item,lim,ys) : String},valid: linked(A,item,lim,ys),
  fuel: {U32.to_nat(U32.sub(n,1)) == count(A,item,lim,ys) : Nat},
  span: K.Span<len,t,i,end,(p ++ q) ++ s>) ->
  D.Read<List<&1,A>,len,t,end,ok,C.n16.go(~A,~item,False{},n,K.cur(len,t,i,end,ok)),Con{x,values(A,item,lim,ys)},s>:
  %Equal.sym(Nat,U32.to_nat(U32.sub(n,1)),count(A,item,lim,ys),fuel) :
    D.Read<List<&1,A>,len,t,end,ok,C.many(~A,~item,_,item(K.cur(len,t,i,end,ok)),Nil{}),Con{x,values(A,item,lim,ys)},s>
  many(~A,~item,len,t,end,ok,lim,s,store,ys,Nil{},item(K.cur(len,t,i,end,ok)),x,
    at_tail(A,len,t,end,ok,item(K.cur(len,t,i,end,ok)),x,q ++ s,text(A,item,lim,ys) ++ s,
      Equal.cong(String,String,z => z ++ s,q,text(A,item,lim,ys),link),
      step(len,t,i,end,ok,q ++ s,store,D.transport(len,t,i,end,(p ++ q) ++ s,p ++ (q ++ s),P.append_assoc(p,q,s),span))),valid)

def empty(~A: Type,~item: C.Cur -> C.Cur & A,+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+lim: Nat,+s: String,
  store: K.Store<len,t,lim>,span: K.Span<len,t,i,end,E.m16(0) ++ s>) ->
  D.Read<List<&1,A>,len,t,end,ok,C.list16(~A,~item,K.cur(len,t,i,end,ok)),Nil{},s>:
  D.bind(U32,List<&1,A>,len,t,end,ok,C.uint(K.cur(len,t,i,end,ok),2),0,s,r => C.n16.dec(~A,~item,r),Nil{},s,
    R.u16(len,t,i,end,ok,s,lim,0,store,span,{==}),j => q => D.returned(List<&1,A>,len,t,j,end,ok,Nil{},s,q))

def nonzero(+n: U32,+r: Nat,width: {U32.to_nat(n) == 1n+r : Nat}) -> {U32.is_eq(n,0) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_eq(n,0),Nat.is_eq(U32.to_nat(n),0n),L.u32_is_eq_nat(n,0)) : {_ == False{} : Bool}
  %Equal.sym(Nat,U32.to_nat(n),1n+r,width) : {Nat.is_eq(_,0n) == False{} : Bool}
  {==}

def decrement(+n: U32,+r: Nat,+width: {U32.to_nat(n) == 1n+r : Nat}) -> {U32.to_nat(U32.sub(n,1)) == r : Nat}:
  +ge : N.le(1n,U32.to_nat(n)) = (%Equal.sym(Nat,U32.to_nat(n),1n+r,width) : N.le(1n,_); N.le_add_right(1n,r))
  Equal.trans(Nat,U32.to_nat(U32.sub(n,1)),Nat.sub(U32.to_nat(n),1n),r,L.u32_sub_nat(n,1,ge),
    (%Equal.sym(Nat,U32.to_nat(n),1n+r,width) : {Nat.sub(_,1n) == r : Nat}; N.sub_zero(r)))

def count_step(~A: Type,~item: C.Cur -> C.Cur & A,+len: U32,+t: T.Tree<U32>,+at: U32,+end: U32,+ok: Bool,+lim: Nat,+s: String,
  +store: K.Store<len,t,lim>,+n: U32,+p: String,+q: String,-x: A,ys: Items<A,item,lim>,
  step: @+l: U32 -> @+u: T.Tree<U32> -> @+i: U32 -> @+e: U32 -> @+o: Bool -> @+r: String -> K.Store<l,u,lim> -> K.Span<l,u,i,e,p ++ r> ->
    D.Read<A,l,u,e,o,item(K.cur(l,u,i,e,o)),x,r>,
  link: {q == text(A,item,lim,ys) : String},valid: linked(A,item,lim,ys),
  fuel: {U32.to_nat(U32.sub(n,1)) == count(A,item,lim,ys) : Nat},nz: {U32.is_eq(n,0) == False{} : Bool},
  head: D.Read<U32,len,t,end,ok,C.uint(K.cur(len,t,at,end,ok),2),n,(p ++ q) ++ s>) ->
  D.Read<List<&1,A>,len,t,end,ok,C.list16(~A,~item,K.cur(len,t,at,end,ok)),Con{x,values(A,item,lim,ys)},s>:
  D.Read{+j,e,span} = head
  %Equal.sym(C.Cur & U32,C.uint(K.cur(len,t,at,end,ok),2),(K.cur(len,t,j,end,ok),n),e) :
    D.Read<List<&1,A>,len,t,end,ok,C.n16.dec(~A,~item,_),Con{x,values(A,item,lim,ys)},s>
  %Equal.sym(Bool,U32.is_eq(n,0),False{},nz) :
    D.Read<List<&1,A>,len,t,end,ok,C.n16.go(~A,~item,_,n,K.cur(len,t,j,end,ok)),Con{x,values(A,item,lim,ys)},s>
  nonempty(~A,~item,len,t,j,end,ok,lim,s,store,n,p,q,x,ys,step,link,valid,fuel,span)

def list16_more(~A: Type,~item: C.Cur -> C.Cur & A,+len: U32,+t: T.Tree<U32>,+at: U32,+end: U32,+ok: Bool,+lim: Nat,+s: String,
  +store: K.Store<len,t,lim>,+n: U32,+p: String,+q: String,+k: Nat,-x: A,ys: Items<A,item,lim>,
  step: @+l: U32 -> @+u: T.Tree<U32> -> @+i: U32 -> @+e: U32 -> @+o: Bool -> @+r: String -> K.Store<l,u,lim> -> K.Span<l,u,i,e,p ++ r> ->
    D.Read<A,l,u,e,o,item(K.cur(l,u,i,e,o)),x,r>,
  link: {q == text(A,item,lim,ys) : String},+nc: {k == count(A,item,lim,ys) : Nat},valid: linked(A,item,lim,ys),
  +width: {U32.to_nat(n) == 1n+k : Nat},narrow: {U32.shrn(n,16n) == 0 : U32},
  span: K.Span<len,t,at,end,E.m16(n) ++ ((p ++ q) ++ s)>) ->
  D.Read<List<&1,A>,len,t,end,ok,C.list16(~A,~item,K.cur(len,t,at,end,ok)),Con{x,values(A,item,lim,ys)},s>:
  count_step(~A,~item,len,t,at,end,ok,lim,s,store,n,p,q,x,ys,step,link,valid,
    (%nc : {U32.to_nat(U32.sub(n,1)) == _ : Nat}; decrement(n,k,width)),nonzero(n,k,width),
    R.u16(len,t,at,end,ok,(p ++ q) ++ s,lim,n,store,span,narrow))

def list16(~A: Type,~item: C.Cur -> C.Cur & A,+len: U32,+t: T.Tree<U32>,+at: U32,+end: U32,+ok: Bool,+lim: Nat,+s: String,
  +store: K.Store<len,t,lim>,+n: U32,xs: Items<A,item,lim>,
  valid: linked(A,item,lim,xs),width: {U32.to_nat(n) == count(A,item,lim,xs) : Nat},narrow: {U32.shrn(n,16n) == 0 : U32},
  span: K.Span<len,t,at,end,E.m16(n) ++ (text(A,item,lim,xs) ++ s)>) ->
  D.Read<List<&1,A>,len,t,end,ok,C.list16(~A,~item,K.cur(len,t,at,end,ok)),values(A,item,lim,xs),s>:
  match xs:
    case NoItems{}:
      +zero = L.u32_to_nat_inj(n,0,width)
      empty(~A,~item,len,t,at,end,ok,lim,s,store,
        (%zero : K.Span<len,t,at,end,E.m16(_) ++ s>; span))
    case ItemThen{+p,+q,+k,x,step,ys}:
      (link,(nc,rest)) = valid
      list16_more(~A,~item,len,t,at,end,ok,lim,s,store,n,p,q,k,x,ys,step,link,nc,rest,width,narrow,span)