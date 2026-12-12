import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as R
import ./decode-finish-proof.bend as End
import ./encode-value-proof.bend as W
import ./encode-lanes-proof.bend as E
import ../lemmas/array.bend as T

def Body(+mode: U32,+tag: U32,-m: C.Front,+s: String,+lim: Nat) -> Type:
  @+len: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+end: U32 -> K.Store<len,t,lim> -> K.Span<len,t,i,end,s> ->
    D.Read<C.Front,len,t,end,True{},C.fe.tagged(tag,mode,K.cur(len,t,i,end,True{})),m,SNil{}>

def length(+mode: U32,+tag: U32,+size: U32,+len: U32,+t: T.Tree<U32>,+i: U32,+lim: Nat,+p: String,-m: C.Front,
  +store: K.Store<len,t,lim>,fit: {U32.add(size,1) == len : U32},decoder: Body(mode,tag,m,p,lim),
  size_read: D.Read<U32,len,t,len,True{},C.uint(K.cur(len,t,i,len,True{}),4),size,p>) ->
  {C.fe.fin(C.fe.len(tag,mode,C.uint(K.cur(len,t,i,len,True{}),4))) == Some{m} : Maybe<&1,C.Front>}:
  D.Read{+j,e,rest} = size_read
  %Equal.sym(C.Cur & U32,C.uint(K.cur(len,t,i,len,True{}),4),(K.cur(len,t,j,len,True{}),size),e) :
    {C.fe.fin(C.fe.len(tag,mode,_)) == Some{m} : Maybe<&1,C.Front>}
  %Equal.sym(Bool,U32.is_eq(U32.add(size,1),len),True{},End.same(U32.add(size,1),len,fit)) :
    {C.fe.fin(C.fe.tagged(tag,mode,K.cur(len,t,j,len,_))) == Some{m} : Maybe<&1,C.Front>}
  End.front(len,t,len,C.fe.tagged(tag,mode,K.cur(len,t,j,len,True{})),m,decoder(len,t,j,len,store,rest))

def tag_read(+mode: U32,+tag: U32,+size: U32,+len: U32,+t: T.Tree<U32>,+lim: Nat,+p: String,-m: C.Front,
  +store: K.Store<len,t,lim>,fit: {U32.add(size,1) == len : U32},decoder: Body(mode,tag,m,p,lim),
  tag_step: D.Read<U32,len,t,len,True{},C.uint(K.cur(len,t,0,len,True{}),1),tag,E.m32(size) ++ p>) ->
  {C.fe.fin(C.fe.tag(mode,C.uint(K.cur(len,t,0,len,True{}),1))) == Some{m} : Maybe<&1,C.Front>}:
  D.Read{+i,e,rest} = tag_step
  %Equal.sym(C.Cur & U32,C.uint(K.cur(len,t,0,len,True{}),1),(K.cur(len,t,i,len,True{}),tag),e) :
    {C.fe.fin(C.fe.tag(mode,_)) == Some{m} : Maybe<&1,C.Front>}
  length(mode,tag,size,len,t,i,lim,p,m,store,fit,decoder,R.u32(len,t,i,len,True{},p,lim,size,store,rest))

def StartupBody(+code: U32,-m: C.Front,+s: String,+lim: Nat) -> Type:
  @+len: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+end: U32 -> K.Store<len,t,lim> -> K.Span<len,t,i,end,s> ->
    D.Read<C.Front,len,t,end,True{},C.fe.pkt(code,K.cur(len,t,i,end,True{})),m,SNil{}>

def startup_code(+code: U32,+len: U32,+t: T.Tree<U32>,+i: U32,+lim: Nat,+p: String,-m: C.Front,
  store: K.Store<len,t,lim>,decoder: StartupBody(code,m,p,lim),
  code_read: D.Read<U32,len,t,len,True{},C.uint(K.cur(len,t,i,len,True{}),4),code,p>) ->
  {C.fe.fin(C.fe.code(C.uint(K.cur(len,t,i,len,True{}),4))) == Some{m} : Maybe<&1,C.Front>}:
  D.Read{+j,e,rest} = code_read
  %Equal.sym(C.Cur & U32,C.uint(K.cur(len,t,i,len,True{}),4),(K.cur(len,t,j,len,True{}),code),e) :
    {C.fe.fin(C.fe.code(_)) == Some{m} : Maybe<&1,C.Front>}
  End.front(len,t,len,C.fe.pkt(code,K.cur(len,t,j,len,True{})),m,decoder(len,t,j,len,store,rest))

def startup(+code: U32,+len: U32,+t: T.Tree<U32>,+lim: Nat,+p: String,-m: C.Front,
  +store: K.Store<len,t,lim>,decoder: StartupBody(code,m,p,lim),
  header: D.Read<U32,len,t,len,True{},C.uint(K.cur(len,t,0,len,True{}),4),len,E.m32(code) ++ p>) ->
  {C.decode.front(0,K.bytes(len,t)) == Some{m} : Maybe<&1,C.Front>}:
  D.Read{+i,e,rest} = header
  %Equal.sym(C.Cur & U32,C.uint(K.cur(len,t,0,len,True{}),4),(K.cur(len,t,i,len,True{}),len),e) :
    {C.fe.fin(C.fe.plen(_)) == Some{m} : Maybe<&1,C.Front>}
  %Equal.sym(Bool,U32.is_eq(len,len),True{},End.same(len,len,{==})) :
    {C.fe.fin(C.fe.code(C.uint(K.cur(len,t,i,len,_),4))) == Some{m} : Maybe<&1,C.Front>}
  startup_code(code,len,t,i,lim,p,m,store,decoder,R.u32(len,t,i,len,True{},p,lim,code,store,rest))

type Mode is Data:
  PassMode{}
  InitialMode{}
  ResponseMode{}

def mode(p: Mode) -> U32:
  match p:
    case PassMode{}: 1
    case InitialMode{}: 2
    case ResponseMode{}: 3

def tagged_start(phase: Mode,+len: U32,+t: T.Tree<U32>,-m: C.Front,
  body: {C.fe.fin(C.fe.tag(mode(phase),C.uint(K.cur(len,t,0,len,True{}),1))) == Some{m} : Maybe<&1,C.Front>}) ->
  {C.decode.front(mode(phase),K.bytes(len,t)) == Some{m} : Maybe<&1,C.Front>}:
  match phase:
    case PassMode{}: body
    case InitialMode{}: body
    case ResponseMode{}: body