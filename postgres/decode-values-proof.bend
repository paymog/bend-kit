import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-compose-proof.bend as Cursor
import ./decode-fields-proof.bend as D
import ./feed-proof.bend as F
import ./feed-view-proof.bend as V
import ./window-rest-proof.bend as R
import ./encode-lanes-proof.bend as E
import ./encode-value-proof.bend as W
import ../bits/field-proof.bend as Bit
import ../bytes/append-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def u8(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+tail: String,+lim: Nat,+v: U32,
  store: K.Store<len,t,lim>,span: K.Span<len,t,i,end,W.one(v) ++ tail>) ->
  D.Read<U32,len,t,end,ok,C.uint(K.cur(len,t,i,end,ok),1),B.b8(v),tail>:
  D.uint(len,t,i,end,ok,W.one(v),tail,1,lim,B.b8(v),store,span,{==},Bit.u32_zero_or(B.b8(v)))

def u16(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+tail: String,+lim: Nat,+v: U32,
  store: K.Store<len,t,lim>,span: K.Span<len,t,i,end,E.m16(v) ++ tail>,valid: {U32.shrn(v,16n) == 0 : U32}) ->
  D.Read<U32,len,t,end,ok,C.uint(K.cur(len,t,i,end,ok),2),v,tail>:
  D.uint(len,t,i,end,ok,E.m16(v),tail,2,lim,v,store,span,{==},W.value16(v,valid))

def u32(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+tail: String,+lim: Nat,+v: U32,
  store: K.Store<len,t,lim>,span: K.Span<len,t,i,end,E.m32(v) ++ tail>) ->
  D.Read<U32,len,t,end,ok,C.uint(K.cur(len,t,i,end,ok),4),v,tail>:
  D.uint(len,t,i,end,ok,E.m32(v),tail,4,lim,v,store,span,{==},W.value32(v))

def recast(-A: Type,+len: U32,+t: T.Tree<U32>,+end: U32,+ok: Bool,-x: C.Cur & A,-y: C.Cur & A,-v: A,+tail: String,
  e: {x == y : C.Cur & A},read: D.Read<A,len,t,end,ok,y,v,tail>) -> D.Read<A,len,t,end,ok,x,v,tail>:
  %Equal.sym(C.Cur & A,x,y,e) : D.Read<A,len,t,end,ok,_,v,tail>
  read

def end_pos(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,span: K.Span<len,t,i,end,SNil{}>) -> {i == end : U32}:
  K.Span{e,_,_} = span
  L.u32_to_nat_inj(i,end,Equal.sym(Nat,U32.to_nat(end),U32.to_nat(i),
    Equal.trans(Nat,U32.to_nat(end),Nat.add(U32.to_nat(i),0n),U32.to_nat(i),e,N.add_zero(U32.to_nat(i)))))

def none_value(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+tail: String,
  r: D.Read<U32,len,t,end,ok,C.uint(K.cur(len,t,i,end,ok),4),4294967295,tail>) ->
  D.Read<Maybe<&1,B.Bytes>,len,t,end,ok,C.col(K.cur(len,t,i,end,ok)),None{},tail>:
  D.Read{+j,e,rest} = r
  D.Read{j,(%Equal.sym(C.Cur & U32,C.uint(K.cur(len,t,i,end,ok),4),(K.cur(len,t,j,end,ok),4294967295),e) :
    {C.col.len(_) == (K.cur(len,t,j,end,ok),None{}) : C.Cur & Maybe<&1,B.Bytes>}; {==}),rest}

def null(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+tail: String,+lim: Nat,
  store: K.Store<len,t,lim>,span: K.Span<len,t,i,end,E.m32(4294967295) ++ tail>) ->
  D.Read<Maybe<&1,B.Bytes>,len,t,end,ok,C.col(K.cur(len,t,i,end,ok)),None{},tail>:
  none_value(len,t,i,end,ok,tail,u32(len,t,i,end,ok,tail,lim,4294967295,store,span))

def some_value(+len: U32,+t: T.Tree<U32>,+i: U32,+j: U32,+end: U32,+ok: Bool,+m: U32,+u: T.Tree<U32>,+tail: String,
  count: {C.uint(K.cur(len,t,i,end,ok),4) == (K.cur(len,t,j,end,ok),m) : C.Cur & U32},
  nonnull: {U32.is_eq(m,4294967295) == False{} : Bool},r: D.Read<B.Bytes,len,t,end,ok,C.take(K.cur(len,t,j,end,ok),m),K.bytes(m,u),tail>) ->
  D.Read<Maybe<&1,B.Bytes>,len,t,end,ok,C.col(K.cur(len,t,i,end,ok)),Some{K.bytes(m,u)},tail>:
  D.Read{+k,e,rest} = r
  D.Read{k,(%Equal.sym(C.Cur & U32,C.uint(K.cur(len,t,i,end,ok),4),(K.cur(len,t,j,end,ok),m),count) :
    {C.col.len(_) == (K.cur(len,t,k,end,ok),Some{K.bytes(m,u)}) : C.Cur & Maybe<&1,B.Bytes>};
    %Equal.sym(Bool,U32.is_eq(m,4294967295),False{},nonnull) : {C.col.of(_,m,K.cur(len,t,j,end,ok)) == (K.cur(len,t,k,end,ok),Some{K.bytes(m,u)}) : C.Cur & Maybe<&1,B.Bytes>};
    %Equal.sym(C.Cur & B.Bytes,C.take(K.cur(len,t,j,end,ok),m),(K.cur(len,t,k,end,ok),K.bytes(m,u)),e) :
    {C.col.some(_) == (K.cur(len,t,k,end,ok),Some{K.bytes(m,u)}) : C.Cur & Maybe<&1,B.Bytes>}; {==}),rest}

def got_size(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+m: U32,+u: T.Tree<U32>,+tail: String,+lim: Nat,
  src: K.Store<len,t,lim>,dst: K.Store<m,u,lim>,nonnull: {U32.is_eq(m,4294967295) == False{} : Bool},
  n: D.Read<U32,len,t,end,ok,C.uint(K.cur(len,t,i,end,ok),4),m,F.octets(m,u) ++ tail>) ->
  D.Read<Maybe<&1,B.Bytes>,len,t,end,ok,C.col(K.cur(len,t,i,end,ok)),Some{K.bytes(m,u)},tail>:
  D.Read{+j,e,rest} = n
  some_value(len,t,i,j,end,ok,m,u,tail,e,nonnull,D.take(len,t,j,end,ok,m,u,tail,lim,src,dst,rest))

def some(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+m: U32,+u: T.Tree<U32>,+tail: String,+lim: Nat,
  +src: K.Store<len,t,lim>,dst: K.Store<m,u,lim>,nonnull: {U32.is_eq(m,4294967295) == False{} : Bool},
  span: K.Span<len,t,i,end,E.m32(m) ++ (F.octets(m,u) ++ tail)>) ->
  D.Read<Maybe<&1,B.Bytes>,len,t,end,ok,C.col(K.cur(len,t,i,end,ok)),Some{K.bytes(m,u)},tail>:
  got_size(len,t,i,end,ok,m,u,tail,lim,src,dst,nonnull,u32(len,t,i,end,ok,F.octets(m,u) ++ tail,lim,m,src,span))

def rest(+len: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+m: U32,+u: T.Tree<U32>,+lim: Nat,
  src: K.Store<len,t,lim>,dst: K.Store<m,u,lim>,+span: K.Span<len,t,i,end,F.octets(m,u)>) ->
  D.Read<B.Bytes,len,t,end,ok,C.rest(K.cur(len,t,i,end,ok)),K.bytes(m,u),SNil{}>:
  +s = F.octets(m,u)
  +n = U32.sub(end,i)
  +width = Equal.trans(Nat,U32.to_nat(n),String.length(s),U32.to_nat(m),Cursor.left_width(len,t,i,end,s,span),V.size(m,u))
  %Equal.sym(U32,n,m,L.u32_to_nat_inj(n,m,width)) : D.Read<B.Bytes,len,t,end,ok,C.take(K.cur(len,t,i,end,ok),_),K.bytes(m,u),SNil{}>
  D.take(len,t,i,end,ok,m,u,SNil{},lim,src,dst,D.transport(len,t,i,end,s,s ++ SNil{},Equal.sym(String,s ++ SNil{},s,A.append_nil(s)),span))