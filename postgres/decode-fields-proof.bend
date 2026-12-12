import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cut-proof.bend as Cut
import ./cursor-cstr-proof.bend as Cstr
import ./nul-proof.bend as Nil
import ./frame-header-proof.bend as H
import ./frame-span-proof.bend as S
import ./feed-proof.bend as F
import ./feed-view-proof.bend as V
import ./uint-proof.bend as U
import ./window-proof.bend as W
import ./window-rest-proof.bend as R
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

type Read<-A: Type,-len: U32,-t: T.Tree<U32>,-edge: U32,-ok: Bool,-out: C.Cur & A,-value: A,-tail: String> is Type:
  Read{pos: U32,step: {out == (K.cur(len,t,pos,edge,ok),value) : C.Cur & A},span: K.Span<len,t,pos,edge,tail>}

def transport(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+a: String,+b: String,e: {a == b : String},v: K.Span<len,t,i,end,a>) -> K.Span<len,t,i,end,b>:
  %e : K.Span<len,t,i,end,_>
  v

def advance(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+p: String,+tail: String,+n: U32,
  +width: {String.length(p) == U32.to_nat(n) : Nat},+span: K.Span<len,t,i,end,p ++ tail>) -> K.Span<len,t,U32.add(i,n),end,tail>:
  K.Span{edge,loaded,_} = span
  +a = U32.to_nat(i)
  +b = U32.to_nat(n)
  +fit = K.size_fit(i,end,len,b,String.length(p ++ tail),edge,loaded,H.room(p,tail,b,width))
  R.advance(len,t,i,U32.add(i,n),end,p,tail,(%Equal.sym(Nat,String.length(p),b,width) : {U32.to_nat(U32.add(i,n)) == Nat.add(a,_) : Nat}; S.move(len,i,n,fit)),span)

def uint(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+p: String,+tail: String,+n: U32,+lim: Nat,+v: U32,
  store: K.Store<len,t,lim>,+span: K.Span<len,t,i,end,p ++ tail>,+width: {String.length(p) == U32.to_nat(n) : Nat},e: {U.word(p,0) == v : U32}) ->
  Read<U32,len,t,end,ok,C.uint(K.cur(len,t,i,end,ok),n),v,tail>:
  +b = U32.to_nat(n)
  -at = K.cur(len,t,U32.add(i,n),end,ok)
  +fit = H.room(p,tail,b,width)
  +prefix : {String.take(p ++ tail,b) == p : String} = (%width : {String.take(p ++ tail,_) == p : String}; R.take_prefix(p,tail))
  Read{U32.add(i,n),
    (%e : {C.uint(K.cur(len,t,i,end,ok),n) == (at,_) : C.Cur & U32};
     %prefix : {C.uint(K.cur(len,t,i,end,ok),n) == (at,U.word(_,0)) : C.Cur & U32}; K.uint(len,t,i,end,ok,n,p ++ tail,lim,store,span,fit)),
    advance(len,t,i,end,p,tail,n,width,span)}

def exact_cut(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+n: U32,+sz: U32,+u: T.Tree<U32>,+tail: String,+lim: Nat,
  +src: K.Store<len,t,lim>,dst: K.Store<sz,u,lim>,span: K.Span<len,t,i,end,F.octets(sz,u) ++ tail>,width: {U32.to_nat(n) == U32.to_nat(sz) : Nat}) ->
  {K.bytes(Cut.count(len,i,n),Cut.tree(len,t,i,n)) == K.bytes(sz,u) : B.Bytes}:
  K.Span{_,_,view} = span
  +size = U32.to_nat(n)
  +text = F.octets(sz,u)
  +fit = Equal.trans(Nat,String.length(text),U32.to_nat(sz),size,V.size(sz,u),Equal.sym(Nat,size,U32.to_nat(sz),width))
  +x = Cut.count(len,i,n)
  +xt = Cut.tree(len,t,i,n)
  Cut.same_store(x,xt,sz,u,lim,Cut.slice_store(len,t,i,n,lim,src),dst,
    Equal.trans(String,F.octets(x,xt),W.after(F.octets(len,t),i,size),text,Cut.slice_view(len,t,i,n,lim,src),H.prefix(F.octets(len,t),i,text,tail,size,fit,view)))

def take(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+sz: U32,+u: T.Tree<U32>,+tail: String,+lim: Nat,
  src: K.Store<len,t,lim>,dst: K.Store<sz,u,lim>,+span: K.Span<len,t,i,end,F.octets(sz,u) ++ tail>) ->
  Read<B.Bytes,len,t,end,ok,C.take(K.cur(len,t,i,end,ok),sz),K.bytes(sz,u),tail>:
  +text = F.octets(sz,u)
  +width = V.size(sz,u)
  -at = K.cur(len,t,U32.add(i,sz),end,ok)
  Read{U32.add(i,sz),(%exact_cut(len,t,i,end,sz,sz,u,tail,lim,src,dst,span,{==}) : {C.take(K.cur(len,t,i,end,ok),sz) == (at,_) : C.Cur & B.Bytes};
    Cut.take(len,t,i,end,ok,sz,text ++ tail,span,H.room(text,tail,U32.to_nat(sz),width))),advance(len,t,i,end,text,tail,sz,width,span)}

def close_cstr(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+sz: U32,+u: T.Tree<U32>,+tail: String,+lim: Nat,
  src: K.Store<len,t,lim>,dst: K.Store<sz,u,lim>,span: K.Span<len,t,i,end,(F.octets(sz,u) ++ C.nul()) ++ tail>,
  found: Cstr.Found<len,t,i,end,ok,F.octets(sz,u),tail>) -> Read<B.Bytes,len,t,end,ok,C.cstr(K.cur(len,t,i,end,ok)),K.bytes(sz,u),tail>:
  Cstr.ReadNul{+j,w,e,rest} = found
  +n = U32.sub(j,i)
  +p = F.octets(sz,u)
  -at = K.cur(len,t,U32.add(j,1),end,ok)
  +width = Equal.trans(Nat,U32.to_nat(n),String.length(p),U32.to_nat(sz),w,V.size(sz,u))
  Read{U32.add(j,1),
    (%exact_cut(len,t,i,end,n,sz,u,C.nul() ++ tail,lim,src,dst,transport(len,t,i,end,(p ++ C.nul()) ++ tail,p ++ (C.nul() ++ tail),P.append_assoc(p,C.nul(),tail),span),width) :
      {C.cstr(K.cur(len,t,i,end,ok)) == (at,_) : C.Cur & B.Bytes}; e),rest}

def cstr(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+sz: U32,+u: T.Tree<U32>,+tail: String,+lim: Nat,
  +src: K.Store<len,t,lim>,dst: K.Store<sz,u,lim>,+span: K.Span<len,t,i,end,(F.octets(sz,u) ++ C.nul()) ++ tail>,clean: Nil.NulFree(F.octets(sz,u))) ->
  Read<B.Bytes,len,t,end,ok,C.cstr(K.cur(len,t,i,end,ok)),K.bytes(sz,u),tail>:
  close_cstr(len,t,i,end,ok,sz,u,tail,lim,src,dst,span,Cstr.found(len,t,i,end,ok,F.octets(sz,u),tail,lim,src,span,clean))

def bind(-A: Type,-Zt: Type,+len: U32,+t: T.Tree<U32>,+end: U32,+ok: Bool,-out: C.Cur & A,-value: A,+middle: String,
  -f: (C.Cur & A) -> (C.Cur & Zt),-answer: Zt,+tail: String,
  read: Read<A,len,t,end,ok,out,value,middle>,
  next: @+j: U32 -> K.Span<len,t,j,end,middle> -> Read<Zt,len,t,end,ok,f((K.cur(len,t,j,end,ok),value)),answer,tail>) ->
  Read<Zt,len,t,end,ok,f(out),answer,tail>:
  Read{+j,eq,span} = read
  %Equal.sym(C.Cur & A,out,(K.cur(len,t,j,end,ok),value),eq) : Read<Zt,len,t,end,ok,f(_),answer,tail>
  next(j,span)

def returned(-A: Type,+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,-value: A,+s: String,span: K.Span<len,t,i,end,s>) ->
  Read<A,len,t,end,ok,(K.cur(len,t,i,end,ok),value),value,s>:
  Read{i,{==},span}
