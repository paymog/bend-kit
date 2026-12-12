import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as R
import ./feed-proof.bend as F
import ./nul-proof.bend as Nul
import ./encode-lanes-proof.bend as E
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B

def front_closed(-A: Type,+l: U32,+t: T.Tree<U32>,+e: U32,-r: C.Cur & A,-x: A,-f: A -> C.Front,
  read: D.Read<A,l,t,e,True{},r,x,SNil{}>) -> D.Read<C.Front,l,t,e,True{},C.one.f(A,f,r),f(x),SNil{}>:
  D.bind(A,C.Front,l,t,e,True{},r,x,SNil{},v => C.one.f(A,f,v),f(x),SNil{},read,
    j => q => D.returned(C.Front,l,t,j,e,True{},f(x),SNil{},q))

def password(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,
  src: K.Store<l,t,lim>,dst: K.Store<n,u,lim>,span: K.Span<l,t,i,e,F.octets(n,u) ++ C.nul()>,clean: Nul.NulFree(F.octets(n,u))) ->
  D.Read<C.Front,l,t,e,True{},C.fe.tagged(112,1,K.cur(l,t,i,e,True{})),C.Password{K.bytes(n,u)},SNil{}>:
  +s = F.octets(n,u) ++ C.nul()
  front_closed(B.Bytes,l,t,e,C.cstr(K.cur(l,t,i,e,True{})),K.bytes(n,u),v => C.Password{v},
    D.cstr(l,t,i,e,True{},n,u,SNil{},lim,src,dst,D.transport(l,t,i,e,s,s ++ SNil{},Equal.sym(String,s ++ SNil{},s,P.append_nil(s)),span),clean))

def response(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,
  src: K.Store<l,t,lim>,dst: K.Store<n,u,lim>,span: K.Span<l,t,i,e,F.octets(n,u)>) ->
  D.Read<C.Front,l,t,e,True{},C.fe.tagged(112,3,K.cur(l,t,i,e,True{})),C.SASLResponse{K.bytes(n,u)},SNil{}>:
  front_closed(B.Bytes,l,t,e,C.rest(K.cur(l,t,i,e,True{})),K.bytes(n,u),v => C.SASLResponse{v},R.rest(l,t,i,e,True{},n,u,lim,src,dst,span))

def exec_tail(+l: U32,+t: T.Tree<U32>,+e: U32,-name: B.Bytes,+max: U32,-r: C.Cur & U32,
  read: D.Read<U32,l,t,e,True{},r,max,SNil{}>) -> D.Read<C.Front,l,t,e,True{},C.fe.exec(name,r),C.Execute{name,max},SNil{}>:
  D.bind(U32,C.Front,l,t,e,True{},r,max,SNil{},z => C.fe.exec(name,z),C.Execute{name,max},SNil{},read,
    j => q => D.returned(C.Front,l,t,j,e,True{},C.Execute{name,max},SNil{},q))

def execute(+mode: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+u: T.Tree<U32>,+max: U32,+lim: Nat,
  +src: K.Store<l,t,lim>,dst: K.Store<n,u,lim>,span: K.Span<l,t,i,e,(F.octets(n,u) ++ C.nul()) ++ E.m32(max)>,clean: Nul.NulFree(F.octets(n,u))) ->
  D.Read<C.Front,l,t,e,True{},C.fe.tagged(69,mode,K.cur(l,t,i,e,True{})),C.Execute{K.bytes(n,u),max},SNil{}>:
  +s = E.m32(max)
  D.bind(B.Bytes,C.Front,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),K.bytes(n,u),s,C.fe.exec.a,C.Execute{K.bytes(n,u),max},SNil{},
    D.cstr(l,t,i,e,True{},n,u,s,lim,src,dst,span,clean),
    j => q => exec_tail(l,t,e,K.bytes(n,u),max,C.uint(K.cur(l,t,j,e,True{}),4),R.u32(l,t,j,e,True{},SNil{},lim,max,src,
      D.transport(l,t,j,e,s,s ++ SNil{},Equal.sym(String,s ++ SNil{},s,P.append_nil(s)),q))))

def sasl_value(+l: U32,+t: T.Tree<U32>,+end: U32,-mech: B.Bytes,-data: B.Bytes,-r: C.Cur & Maybe<&1,B.Bytes>,
  read: D.Read<Maybe<&1,B.Bytes>,l,t,end,True{},r,Some{data},SNil{}>) ->
  D.Read<C.Front,l,t,end,True{},C.fe.sasl(mech,r),C.SASLInitial{mech,data},SNil{}>:
  D.bind(Maybe<&1,B.Bytes>,C.Front,l,t,end,True{},r,Some{data},SNil{},r0 => C.fe.sasl(mech,r0),C.SASLInitial{mech,data},SNil{},read,
    i => q => D.returned(C.Front,l,t,i,end,True{},C.SASLInitial{mech,data},SNil{},q))

def sasl_initial(+l: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+n: U32,+u: T.Tree<U32>,+m: U32,+v: T.Tree<U32>,+lim: Nat,
  +src: K.Store<l,t,lim>,mech: K.Store<n,u,lim>,data: K.Store<m,v,lim>,clean: Nul.NulFree(F.octets(n,u)),
  nonnull: {U32.is_eq(m,4294967295) == False{} : Bool},span: K.Span<l,t,i,end,(F.octets(n,u) ++ C.nul()) ++ (E.m32(m) ++ (F.octets(m,v) ++ SNil{}))>) ->
  D.Read<C.Front,l,t,end,True{},C.fe.tagged(112,2,K.cur(l,t,i,end,True{})),C.SASLInitial{K.bytes(n,u),K.bytes(m,v)},SNil{}>:
  +s = E.m32(m) ++ (F.octets(m,v) ++ SNil{})
  D.bind(B.Bytes,C.Front,l,t,end,True{},C.cstr(K.cur(l,t,i,end,True{})),K.bytes(n,u),s,C.fe.sasl.a,C.SASLInitial{K.bytes(n,u),K.bytes(m,v)},SNil{},
    D.cstr(l,t,i,end,True{},n,u,s,lim,src,mech,span,clean),
    j => q => sasl_value(l,t,end,K.bytes(n,u),K.bytes(m,v),C.col(K.cur(l,t,j,end,True{})),R.some(l,t,j,end,True{},m,v,SNil{},lim,src,data,nonnull,q)))
