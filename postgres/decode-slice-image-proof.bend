import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-compose-proof.bend as Cursor
import ./cursor-cstr-proof.bend as Str
import ./cut-proof.bend as Cut
import ./decode-fields-proof.bend as D
import ./encode-image-proof.bend as I
import ./encode-fields-proof.bend as Enc
import ./feed-proof.bend as F
import ./frame-header-proof.bend as H
import ./nul-proof.bend as Nul
import ./window-proof.bend as W
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def slice_text(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+p: String,+q: String,+lim: Nat,
  store: K.Store<l,t,lim>,width: {String.length(p) == U32.to_nat(n) : Nat},view: K.Span<l,t,i,e,p ++ q>) ->
  {F.octets(Cut.count(l,i,n),Cut.tree(l,t,i,n)) == p : String}:
  K.Span{_,_,exact} = view
  +k = U32.to_nat(n)
  Equal.trans(String,F.octets(Cut.count(l,i,n),Cut.tree(l,t,i,n)),W.after(F.octets(l,t),i,k),p,
    Cut.slice_view(l,t,i,n,lim,store),H.prefix(F.octets(l,t),i,p,q,k,width,exact))

def slice_image(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+p: String,+q: String,+lim: Nat,
  +store: K.Store<l,t,lim>,width: {String.length(p) == U32.to_nat(n) : Nat},span: K.Span<l,t,i,e,p ++ q>) ->
  I.Encoded<K.bytes(Cut.count(l,i,n),Cut.tree(l,t,i,n)),p,lim>:
  I.Encoded{Cut.count(l,i,n),Cut.tree(l,t,i,n),{==},Cut.slice_store(l,t,i,n,lim,store),slice_text(l,t,i,e,n,p,q,lim,store,width,span)}

def read_rest(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+ok: Bool,+p: String,+lim: Nat,
  store: K.Store<l,t,lim>,+span: K.Span<l,t,i,e,p>) ->
  D.Read<B.Bytes,l,t,e,ok,C.rest(K.cur(l,t,i,e,ok)),K.bytes(Cut.count(l,i,U32.sub(e,i)),Cut.tree(l,t,i,U32.sub(e,i))),SNil{}> &
  I.Encoded<K.bytes(Cut.count(l,i,U32.sub(e,i)),Cut.tree(l,t,i,U32.sub(e,i))),p,lim>:
  +n = U32.sub(e,i)
  +w = Cursor.left_width(l,t,i,e,p,span)
  +v : K.Span<l,t,i,e,p ++ SNil{}> = (%Equal.sym(String,p ++ SNil{},p,P.append_nil(p)) : K.Span<l,t,i,e,_>; span)
  (D.Read{U32.add(i,n),Cut.take(l,t,i,e,ok,n,p ++ SNil{},v,H.room(p,SNil{},U32.to_nat(n),Equal.sym(Nat,U32.to_nat(n),String.length(p),w))),
     D.advance(l,t,i,e,p,SNil{},n,Equal.sym(Nat,U32.to_nat(n),String.length(p),w),v)},
   slice_image(l,t,i,e,n,p,SNil{},lim,store,Equal.sym(Nat,U32.to_nat(n),String.length(p),w),v))

def cstr_image(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+j: U32,+p: String,+q: String,+lim: Nat,
  +store: K.Store<l,t,lim>,width: {U32.to_nat(U32.sub(j,i)) == String.length(p) : Nat},
  room: N.lt(Nat.add(String.length(p),4n),lim),cap: N.le(lim,L.pow2(32n)),span: K.Span<l,t,i,e,(p ++ C.nul()) ++ q>) ->
  I.Encoded<C.cstr.enc(K.bytes(Cut.count(l,i,U32.sub(j,i)),Cut.tree(l,t,i,U32.sub(j,i)))),p ++ C.nul(),lim>:
  +n = U32.sub(j,i)
  +suffix = C.nul() ++ q
  +v = D.transport(l,t,i,e,(p ++ C.nul()) ++ q,p ++ suffix,P.append_assoc(p,C.nul(),q),span)
  +m = Cut.count(l,i,n)
  +u = Cut.tree(l,t,i,n)
  +text = slice_text(l,t,i,e,n,p,suffix,lim,store,Equal.sym(Nat,U32.to_nat(n),String.length(p),width),v)
  %text : I.Encoded<C.cstr.enc(K.bytes(m,u)),_ ++ C.nul(),lim>
  Enc.cstr(m,u,lim,Cut.slice_store(l,t,i,n,lim,store),
    (%I.length(m,u,p,text) : N.lt(Nat.add(_,4n),lim); room),cap)
