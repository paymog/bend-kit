import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-fields-proof.bend as D
import ./decode-frame-proof.bend as Frame
import ./back-wire-proof.bend as Back
import ./encode-image-proof.bend as I
import ./encode-fields-proof.bend as Enc
import ./feed-proof.bend as F
import ./frame-header-proof.bend as H
import ./counted-columns-proof.bend as Col
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cstr(+n: U32,+t: T.Tree<U32>) -> String: F.octets(n,t) ++ C.nul()

def command(+n: U32,+u: T.Tree<U32>,+lim: Nat,+own: K.Store<n,u,lim>,clean: Z.NulFree(F.octets(n,u)),
  room: N.lt(Nat.add(String.length(cstr(n,u)),8n),lim),field_room: N.lt(Nat.add(U32.to_nat(n),4n),lim),+cap: N.le(lim,L.pow2(32n)),
  legal: {H.legal(U32.add(Frame.len_of(C.cstr.enc(K.bytes(n,u))),4)) == True{} : Bool}) ->
  Back.next(C.encode.back(C.CommandComplete{K.bytes(n,u)}),C.CommandComplete{K.bytes(n,u)}):
  +s = cstr(n,u)
  Back.body(67,lim,s,C.cstr.enc(K.bytes(n,u)),C.CommandComplete{K.bytes(n,u)},room,cap,legal,
    l => t => i => e => store => span =>
      Back.one(B.Bytes,l,t,e,C.cstr(K.cur(l,t,i,e,True{})),K.bytes(n,u),v => C.CommandComplete{v},
        D.cstr(l,t,i,e,True{},n,u,SNil{},lim,store,own,(%Equal.sym(String,s ++ SNil{},s,P.append_nil(s)) : K.Span<l,t,i,e,_>; span),clean)),
    Enc.cstr(n,u,lim,own,field_room,cap))

def parameter_value(+l: U32,+t: T.Tree<U32>,+e: U32,-name: B.Bytes,-value: B.Bytes,-r: C.Cur & B.Bytes,
  read: D.Read<B.Bytes,l,t,e,True{},r,value,SNil{}>) ->
  D.Read<C.Back,l,t,e,True{},C.ps.b(name,r),C.ParameterStatus{name,value},SNil{}>:
  D.bind(B.Bytes,C.Back,l,t,e,True{},r,value,SNil{},z => C.ps.b(name,z),C.ParameterStatus{name,value},SNil{},read,
    j => q => D.returned(C.Back,l,t,j,e,True{},C.ParameterStatus{name,value},SNil{},q))

def parameter_read(+n: U32,+a: T.Tree<U32>,+v: U32,+b: T.Tree<U32>,+lim: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,
  +store: K.Store<l,t,lim>,name: K.Store<n,a,lim>,value: K.Store<v,b,lim>,cn: Z.NulFree(F.octets(n,a)),cv: Z.NulFree(F.octets(v,b)),
  span: K.Span<l,t,i,e,cstr(n,a) ++ cstr(v,b)>) ->
  D.Read<C.Back,l,t,e,True{},C.back(83,K.cur(l,t,i,e,True{})),C.ParameterStatus{K.bytes(n,a),K.bytes(v,b)},SNil{}>:
  +tail = cstr(v,b)
  D.bind(B.Bytes,C.Back,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),K.bytes(n,a),tail,C.ps.a,C.ParameterStatus{K.bytes(n,a),K.bytes(v,b)},SNil{},
    D.cstr(l,t,i,e,True{},n,a,tail,lim,store,name,span,cn),
    j => q => parameter_value(l,t,e,K.bytes(n,a),K.bytes(v,b),C.cstr(K.cur(l,t,j,e,True{})),
      D.cstr(l,t,j,e,True{},v,b,SNil{},lim,store,value,(%Equal.sym(String,tail ++ SNil{},tail,P.append_nil(tail)) : K.Span<l,t,j,e,_>; q),cv)))

def parameter(+n: U32,+a: T.Tree<U32>,+v: U32,+b: T.Tree<U32>,+lim: Nat,+name: K.Store<n,a,lim>,+value: K.Store<v,b,lim>,
  cn: Z.NulFree(F.octets(n,a)),cv: Z.NulFree(F.octets(v,b)),name_room: N.lt(Nat.add(U32.to_nat(n),4n),lim),value_room: N.lt(Nat.add(U32.to_nat(v),4n),lim),
  room: N.lt(Nat.add(String.length(cstr(n,a) ++ cstr(v,b)),8n),lim),area: N.lt(Nat.add(String.length(cstr(n,a) ++ cstr(v,b)),3n),lim),+cap: N.le(lim,L.pow2(32n)),
  legal: {H.legal(U32.add(Frame.len_of(B.append(C.cstr.enc(K.bytes(n,a)),C.cstr.enc(K.bytes(v,b)))),4)) == True{} : Bool}) ->
  Back.next(C.encode.back(C.ParameterStatus{K.bytes(n,a),K.bytes(v,b)}),C.ParameterStatus{K.bytes(n,a),K.bytes(v,b)}):
  -x = C.cstr.enc(K.bytes(n,a))
  -y = C.cstr.enc(K.bytes(v,b))
  Back.body(83,lim,cstr(n,a) ++ cstr(v,b),B.append(x,y),C.ParameterStatus{K.bytes(n,a),K.bytes(v,b)},room,cap,legal,
    l => t => i => e => store => span => parameter_read(n,a,v,b,lim,l,t,i,e,store,name,value,cn,cv,span),
    I.append(x,y,cstr(n,a),cstr(v,b),lim,Enc.cstr(n,a,lim,name,name_room,cap),Enc.cstr(v,b,lim,value,value_room,cap),area))

def data_row(+xs: Col.Cells(),+lim: Nat,room: N.lt(Nat.add(String.length(Col.wire(xs)),8n),lim),cap: N.le(lim,L.pow2(32n)),
  legal: {H.legal(U32.add(Frame.len_of(C.n16(C.values(Col.values(xs)))),4)) == True{} : Bool},
  checked: I.Encoded<C.n16(C.values(Col.values(xs))),Col.wire(xs),lim> & Col.ReadList(xs,lim)) ->
  Back.next(C.encode.back(C.DataRow{Col.values(xs)}),C.DataRow{Col.values(xs)}):
  (image,read) = checked
  +s = Col.wire(xs)
  Back.body(68,lim,s,C.n16(C.values(Col.values(xs))),C.DataRow{Col.values(xs)},room,cap,legal,
    l => t => i => e => store => span => Back.one(List<&1,Col.Val()>,l,t,e,C.list16(~Col.Val(),~C.col,K.cur(l,t,i,e,True{})),Col.values(xs),v => C.DataRow{v},
      read(l,t,i,e,True{},SNil{},store,(%Equal.sym(String,s ++ SNil{},s,P.append_nil(s)) : K.Span<l,t,i,e,_>; span))),image)
