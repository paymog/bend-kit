import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as R
import ./encode-lanes-proof.bend as E
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T

type Items<-A: Type,-item: C.Cur -> C.Cur & A,-lim: Nat> is Type:
  NoItems{}
  ItemThen{p: String,q: String,x: A,
    step: @+len: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+end: U32 -> @+ok: Bool -> @+r: String -> K.Store<len,t,lim> -> K.Span<len,t,i,end,p ++ r> ->
      D.Read<A,len,t,end,ok,item(K.cur(len,t,i,end,ok)),x,r>,
    rest: Items<A,item,lim>}

def count(-A: Type,-item: C.Cur -> C.Cur & A,+lim: Nat,xs: Items<A,item,lim>) -> Nat:
  match xs:
    case NoItems{}: 0n
    case ItemThen{_,_,_,_,tail}: 1n+count(A,item,lim,tail)

def text(-A: Type,-item: C.Cur -> C.Cur & A,+lim: Nat,xs: Items<A,item,lim>) -> String:
  match xs:
    case NoItems{}: SNil{}
    case ItemThen{p,q,_,_,_}: p ++ q

def linked(-A: Type,-item: C.Cur -> C.Cur & A,+lim: Nat,xs: Items<A,item,lim>) -> Type:
  match xs:
    case NoItems{}: Unit
    case ItemThen{_,q,_,_,ys}: {q == text(A,item,lim,ys) : String} & linked(A,item,lim,ys)

def reversed(-A: Type,-item: C.Cur -> C.Cur & A,+lim: Nat,xs: Items<A,item,lim>,acc: List<&1,A>) -> List<&1,A>:
  match xs:
    case NoItems{}: List.reverse(&1,A,acc)
    case ItemThen{_,_,x,_,ys}: reversed(A,item,lim,ys,Con{x,acc})

def at_tail(-A: Type,+len: U32,+t: T.Tree<U32>,+end: U32,+ok: Bool,-r: C.Cur & A,-x: A,-a: String,-b: String,
  e: {a == b : String},p: D.Read<A,len,t,end,ok,r,x,a>) -> D.Read<A,len,t,end,ok,r,x,b>:
  %e : D.Read<A,len,t,end,ok,r,x,_>
  p

def many(~A: Type,~item: C.Cur -> C.Cur & A,+len: U32,+t: T.Tree<U32>,+end: U32,+ok: Bool,+lim: Nat,+s: String,
  +store: K.Store<len,t,lim>,xs: Items<A,item,lim>,-acc: List<&1,A>,-r: C.Cur & A,-x: A,
  read: D.Read<A,len,t,end,ok,r,x,text(A,item,lim,xs) ++ s>,valid: linked(A,item,lim,xs)) ->
  D.Read<List<&1,A>,len,t,end,ok,C.many(~A,~item,count(A,item,lim,xs),r,acc),reversed(A,item,lim,xs,Con{x,acc}),s>:
  match xs:
    case NoItems{}:
      D.Read{+j,eq,span} = read
      %Equal.sym(C.Cur & A,r,(K.cur(len,t,j,end,ok),x),eq) :
        D.Read<List<&1,A>,len,t,end,ok,C.many(~A,~item,0n,_,acc),List.reverse(&1,A,Con{x,acc}),s>
      D.returned(List<&1,A>,len,t,j,end,ok,List.reverse(&1,A,Con{x,acc}),s,span)
    case ItemThen{+p,+q,y,step,ys}:
      D.Read{+j,eq,span} = read
      (link,rest) = valid
      %Equal.sym(C.Cur & A,r,(K.cur(len,t,j,end,ok),x),eq) :
        D.Read<List<&1,A>,len,t,end,ok,C.many(~A,~item,1n+count(A,item,lim,ys),_,acc),reversed(A,item,lim,ys,Con{y,Con{x,acc}}),s>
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
  D.Read<List<&1,A>,len,t,end,ok,C.n16.go(~A,~item,False{},n,K.cur(len,t,i,end,ok)),reversed(A,item,lim,ys,[x]),s>:
  %Equal.sym(Nat,U32.to_nat(U32.sub(n,1)),count(A,item,lim,ys),fuel) :
    D.Read<List<&1,A>,len,t,end,ok,C.many(~A,~item,_,item(K.cur(len,t,i,end,ok)),Nil{}),reversed(A,item,lim,ys,[x]),s>
  many(~A,~item,len,t,end,ok,lim,s,store,ys,Nil{},item(K.cur(len,t,i,end,ok)),x,
    at_tail(A,len,t,end,ok,item(K.cur(len,t,i,end,ok)),x,q ++ s,text(A,item,lim,ys) ++ s,
      Equal.cong(String,String,z => z ++ s,q,text(A,item,lim,ys),link),
      step(len,t,i,end,ok,q ++ s,store,D.transport(len,t,i,end,(p ++ q) ++ s,p ++ (q ++ s),P.append_assoc(p,q,s),span))),valid)

def empty(~A: Type,~item: C.Cur -> C.Cur & A,+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+lim: Nat,+s: String,
  store: K.Store<len,t,lim>,span: K.Span<len,t,i,end,E.m16(0) ++ s>) ->
  D.Read<List<&1,A>,len,t,end,ok,C.list16(~A,~item,K.cur(len,t,i,end,ok)),Nil{},s>:
  D.bind(U32,List<&1,A>,len,t,end,ok,C.uint(K.cur(len,t,i,end,ok),2),0,s,r => C.n16.dec(~A,~item,r),Nil{},s,
    R.u16(len,t,i,end,ok,s,lim,0,store,span,{==}),j => q => D.returned(List<&1,A>,len,t,j,end,ok,Nil{},s,q))