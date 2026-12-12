import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cut-proof.bend as Cut
import ./decode-fields-proof.bend as D
import ./decode-finish-proof.bend as End
import ./decode-slice-image-proof.bend as Slice
import ./back-wire-proof.bend as Back
import ./feed-proof.bend as F
import ./encode-image-proof.bend as I
import ./frame-next-proof.bend as Next
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B

type Rebuilt<-tag: U32,-len: U32,-t: T.Tree<U32>,-i: U32,-end: U32,-pos: U32,-p: String,-lim: Nat> is Type:
  BadBody{bad: {C.next.body(pos,C.back(tag,K.cur(len,t,i,end,True{}))) == (Next.reader(len,t,pos),C.Bad{}) : C.Reader & C.Next}}
  GoodBody{msg: C.Back,n: U32,u: T.Tree<U32>,
    got: {C.next.body(pos,C.back(tag,K.cur(len,t,i,end,True{}))) == (Next.reader(len,t,end),C.Got{msg}) : C.Reader & C.Next},
    frame: {C.encode.back(msg) == C.frame(tag,K.bytes(n,u)) : B.Bytes},store: K.Store<n,u,lim>,text: {F.octets(n,u) == p : String}}

def raw_finish(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,+n: U32,+u: T.Tree<U32>,
  form: {C.back.form(tag) == C.BUnknown{} : C.BackForm},
  built: D.Read<B.Bytes,l,t,e,True{},C.rest(K.cur(l,t,i,e,True{})),K.bytes(n,u),SNil{}> & I.Encoded<K.bytes(n,u),p,lim>) ->
  Rebuilt<tag,l,t,i,e,pos,p,lim>:
  (read,image) = built
  I.Encoded{+m,+v,shape,store,text} = image
  b = K.bytes(n,u)
  GoodBody{C.Other{tag,b},m,v,
    (%Equal.sym(C.BackForm,C.back.form(tag),C.BUnknown{},form) :
       {C.next.body(pos,C.back.of(_,tag,K.cur(l,t,i,e,True{}))) == (Next.reader(l,t,e),C.Got{C.Other{tag,b}}) : C.Reader & C.Next};
     End.back(l,t,pos,e,C.one(B.Bytes,z => C.Other{tag,z},C.rest(K.cur(l,t,i,e,True{}))),C.Other{tag,b},
       Back.one(B.Bytes,l,t,e,C.rest(K.cur(l,t,i,e,True{})),b,z => C.Other{tag,z},read))),
    Equal.cong(B.Bytes,B.Bytes,z => C.frame(tag,z),b,K.bytes(m,v),shape),store,text}

def raw(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,
  form: {C.back.form(tag) == C.BUnknown{} : C.BackForm},store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,p>) ->
  Rebuilt<tag,l,t,i,e,pos,p,lim>:
  +n = U32.sub(e,i)
  raw_finish(tag,l,t,i,e,pos,p,lim,Cut.count(l,i,n),Cut.tree(l,t,i,n),form,Slice.read_rest(l,t,i,e,True{},p,lim,store,span))
