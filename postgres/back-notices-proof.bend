import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-compose-proof.bend as Cursor
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as V
import ./decode-frame-proof.bend as Frame
import ./back-wire-proof.bend as Back
import ./encode-fields-proof.bend as Enc
import ./encode-image-proof.bend as I
import ./encode-value-proof.bend as W
import ./feed-proof.bend as F
import ./startup-wire-model.bend as Start
import ./frame-header-proof.bend as H
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import ../lemmas/perfect.bend as KNat
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Field is Data:
  NoticeField{code: U32,len: U32,tree: T.Tree<U32>}

def Notices() -> Data: List<&2,Field>

def notice(x: Field) -> C.Notice:
  NoticeField{k,n,t} = x
  C.Notice{k,K.bytes(n,t)}

def values(xs: Notices()) -> List<&1,C.Notice>:
  match xs:
    case Nil{}: Nil{}
    case Con{x,t}: Con{notice(x),values(t)}

def text(xs: Notices()) -> String:
  match xs:
    case Nil{}: C.nul()
    case Con{NoticeField{+k,+n,+t},tail}: (W.one(k) ++ Start.cstr(n,t)) ++ text(tail)

def count(xs: Notices()) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_,t}: 1n+count(t)

def width(+k: U32,+n: U32,+t: T.Tree<U32>,+lim: Nat) -> Data: N.lt(Nat.add(String.length(W.one(k) ++ Start.cstr(n,t)),3n),lim)

def valid(xs: Notices(),+lim: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{NoticeField{+k,+n,+t},tail}:
      K.Store<n,t,lim> & {B.b8(k) == k : U32} & {U32.is_eq(k,0) == False{} : Bool} & Z.NulFree(F.octets(n,t)) &
      N.lt(Nat.add(U32.to_nat(n),4n),lim) & width(k,n,t,lim) & valid(tail,lim)

def readable(xs: Notices(),+lim: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{NoticeField{+k,+n,+t},tail}: K.Store<n,t,lim> & {B.b8(k) == k : U32} & {U32.is_eq(k,0) == False{} : Bool} & Z.NulFree(F.octets(n,t)) & readable(tail,lim)

def enc_cons(+k: U32,+n: U32,+t: T.Tree<U32>,+xs: Notices(),+lim: Nat,+dst: K.Store<n,t,lim>,narrow: {B.b8(k) == k : U32},
  nz: {U32.is_eq(k,0) == False{} : Bool},clean: Z.NulFree(F.octets(n,t)),room: N.lt(Nat.add(U32.to_nat(n),4n),lim),fit: width(k,n,t,lim),
  headroom: N.lt(4n,lim),+cap: N.le(lim,L.pow2(32n)),tail: I.Pieces<C.notices.enc(values(xs)),text(xs),lim> & readable(xs,lim)) ->
  I.Pieces<C.notices.enc(values(Con{NoticeField{k,n,t},xs})),text(Con{NoticeField{k,n,t},xs}),lim> & readable(Con{NoticeField{k,n,t},xs},lim):
  (items,read) = tail
  -b = B.append(C.byte1(k),C.cstr.enc(K.bytes(n,t)))
  +s = W.one(k) ++ Start.cstr(n,t)
  (I.cons(b,C.notices.enc(values(xs)),s,text(xs),lim,
    I.append(C.byte1(k),C.cstr.enc(K.bytes(n,t)),W.one(k),Start.cstr(n,t),lim,I.byte(k,lim,headroom,cap),Enc.cstr(n,t,lim,dst,room,cap),fit),items),
    (dst,narrow,nz,clean,read))

def prepare(+xs: Notices(),+lim: Nat,proof: valid(xs,lim),+headroom: N.lt(4n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  I.Pieces<C.notices.enc(values(xs)),text(xs),lim> & readable(xs,lim):
  match xs:
    case Nil{}: (I.singleton(C.byte1(0),C.nul(),lim,I.byte(0,lim,headroom,cap)),Unit{})
    case Con{NoticeField{+k,+n,+t},+tail}:
      (dst,(narrow,(nz,(clean,(room,(fit,rt)))))) = proof
      enc_cons(k,n,t,tail,lim,dst,narrow,nz,clean,room,fit,headroom,cap,prepare(tail,lim,rt,headroom,cap))

def enough(+xs: Notices()) -> N.le(count(xs),String.length(text(xs))):
  match xs:
    case Nil{}: {==}
    case Con{NoticeField{+k,+n,+t},+ys}:
      +a = W.one(k) ++ Start.cstr(n,t)
      +b = text(ys)
      %Equal.sym(Nat,String.length(a ++ b),Nat.add(String.length(a),String.length(b)),P.length_append(a,b)) : N.le(1n+count(ys),_)
      N.add_le_add(1n,count(ys),String.length(a),String.length(b),N.zero_le(String.length(Start.cstr(n,t))),enough(ys))

def stopped(f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,-acc: List<&1,C.Notice>,span: K.Span<l,t,i,e,SNil{}>) ->
  D.Read<List<&1,C.Notice>,l,t,e,True{},C.notices(f,C.Stop{K.cur(l,t,i,e,True{}),acc}),List.reverse(&1,C.Notice,acc),SNil{}>:
  match f:
    case 0n: D.returned(List<&1,C.Notice>,l,t,i,e,True{},List.reverse(&1,C.Notice,acc),SNil{},span)
    case 1n+_: D.returned(List<&1,C.Notice>,l,t,i,e,True{},List.reverse(&1,C.Notice,acc),SNil{},span)

def stop_read(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-acc: List<&1,C.Notice>,store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,C.nul()>) ->
  D.Read<List<&1,C.Notice>,l,t,e,True{},C.notices(f,C.notice.code(acc,C.uint(K.cur(l,t,i,e,True{}),1))),List.reverse(&1,C.Notice,acc),SNil{}>:
  D.bind(U32,List<&1,C.Notice>,l,t,e,True{},C.uint(K.cur(l,t,i,e,True{}),1),0,SNil{},z => C.notices(f,C.notice.code(acc,z)),List.reverse(&1,C.Notice,acc),SNil{},
    V.u8(l,t,i,e,True{},SNil{},lim,0,store,span),j => q => stopped(f,l,t,j,e,acc,q))

def go(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+k: U32,-acc: List<&1,C.Notice>,-out: List<&1,C.Notice>,nz: {U32.is_eq(k,0) == False{} : Bool},
  continuation: D.Read<List<&1,C.Notice>,l,t,e,True{},C.notices(f,C.notice.push(k,acc,C.cstr(K.cur(l,t,i,e,True{})))),out,SNil{}>) ->
  D.Read<List<&1,C.Notice>,l,t,e,True{},C.notices(1n+f,C.notice.code(acc,(K.cur(l,t,i,e,True{}),k))),out,SNil{}>:
  %Equal.sym(Bool,U32.is_eq(k,0),False{},nz) : D.Read<List<&1,C.Notice>,l,t,e,True{},C.notices(1n+f,C.loop.pick(U32,C.Notice,_,K.cur(l,t,i,e,True{}),k,acc)),out,SNil{}>
  continuation

def run(+xs: Notices(),+extra: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-acc: List<&1,C.Notice>,+store: K.Store<l,t,lim>,
  proof: readable(xs,lim),span: K.Span<l,t,i,e,text(xs)>) ->
  D.Read<List<&1,C.Notice>,l,t,e,True{},C.notices(Nat.add(count(xs),extra),C.notice.code(acc,C.uint(K.cur(l,t,i,e,True{}),1))),List.reverse.go(&1,C.Notice,acc,values(xs)),SNil{}>:
  match xs:
    case Nil{}: stop_read(extra,l,t,i,e,lim,acc,store,span)
    case Con{NoticeField{+k,+n,+u},+ys}:
      (dst,(narrow,(nz,(clean,tail)))) = proof
      +p = W.one(k)
      +v = Start.cstr(n,u)
      +rest = text(ys)
      +f = Nat.add(count(ys),extra)
      -b = K.bytes(n,u)
      -out = List.reverse.go(&1,C.Notice,acc,Con{C.Notice{k,b},values(ys)})
      D.bind(U32,List<&1,C.Notice>,l,t,e,True{},C.uint(K.cur(l,t,i,e,True{}),1),k,v ++ rest,z => C.notices(1n+f,C.notice.code(acc,z)),out,SNil{},
        (%narrow : D.Read<U32,l,t,e,True{},C.uint(K.cur(l,t,i,e,True{}),1),_,v ++ rest>;
         V.u8(l,t,i,e,True{},v ++ rest,lim,k,store,D.transport(l,t,i,e,(p ++ v) ++ rest,p ++ (v ++ rest),P.append_assoc(p,v,rest),span))),
        j => after => go(f,l,t,j,e,k,acc,out,nz,
          D.bind(B.Bytes,List<&1,C.Notice>,l,t,e,True{},C.cstr(K.cur(l,t,j,e,True{})),b,rest,z => C.notices(f,C.notice.push(k,acc,z)),out,SNil{},
            D.cstr(l,t,j,e,True{},n,u,rest,lim,store,dst,after,clean),at => q => run(ys,extra,l,t,at,e,lim,Con{C.Notice{k,b},acc},store,tail,q))))

def decode(+xs: Notices(),+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,store: K.Store<l,t,lim>,proof: readable(xs,lim),+span: K.Span<l,t,i,e,text(xs)>) ->
  D.Read<List<&1,C.Notice>,l,t,e,True{},C.notices.dec(K.cur(l,t,i,e,True{})),values(xs),SNil{}>:
  +n = count(xs)
  +s = text(xs)
  +extra = Nat.sub(String.length(s),n)
  -c = K.cur(l,t,i,e,True{})
  %Equal.sym(Nat,U32.to_nat(U32.sub(e,i)),String.length(s),Cursor.left_width(l,t,i,e,s,span)) :
    D.Read<List<&1,C.Notice>,l,t,e,True{},C.notices(_,C.notice.code(Nil{},C.uint(c,1))),values(xs),SNil{}>
  %KNat.add_sub(n,String.length(s),enough(xs)) : D.Read<List<&1,C.Notice>,l,t,e,True{},C.notices(_,C.notice.code(Nil{},C.uint(c,1))),values(xs),SNil{}>
  run(xs,extra,l,t,i,e,lim,Nil{},store,proof,span)

def kind(error: Bool) -> U32:
  match error:
    case True{}: 69
    case False{}: 78

def message(error: Bool,xs: List<&1,C.Notice>) -> C.Back:
  match error:
    case True{}: C.ErrorResponse{xs}
    case False{}: C.NoticeResponse{xs}

def payload_read(+error: Bool,+xs: Notices(),+lim: Nat,proof: readable(xs,lim)) -> Frame.BackBody(B.b8(kind(error)),message(error,values(xs)),text(xs),lim):
  match error:
    case True{}:
      l => t => i => e => store => span => Back.one(List<&1,C.Notice>,l,t,e,C.notices.dec(K.cur(l,t,i,e,True{})),values(xs),v => C.ErrorResponse{v},decode(xs,l,t,i,e,lim,store,proof,span))
    case False{}:
      l => t => i => e => store => span => Back.one(List<&1,C.Notice>,l,t,e,C.notices.dec(K.cur(l,t,i,e,True{})),values(xs),v => C.NoticeResponse{v},decode(xs,l,t,i,e,lim,store,proof,span))

def encoded(error: Bool,-xs: List<&1,C.Notice>) -> {C.encode.back(message(error,xs)) == C.frame(kind(error),B.concat(C.notices.enc(xs))) : B.Bytes}:
  match error:
    case True{}: {==}
    case False{}: {==}

def roundtrip(+error: Bool,+xs: Notices(),+lim: Nat,room: N.lt(Nat.add(String.length(text(xs)),8n),lim),space: N.lt(Nat.add(String.length(text(xs)),3n),lim),+cap: N.le(lim,L.pow2(32n)),
  legal: {H.legal(U32.add(Frame.len_of(B.concat(C.notices.enc(values(xs)))),4)) == True{} : Bool},parts: I.Pieces<C.notices.enc(values(xs)),text(xs),lim> & readable(xs,lim)) ->
  Back.next(C.encode.back(message(error,values(xs))),message(error,values(xs))):
  (pieces,proof) = parts
  -b = B.concat(C.notices.enc(values(xs)))
  -m = message(error,values(xs))
  %Equal.sym(B.Bytes,C.encode.back(m),C.frame(kind(error),b),encoded(error,values(xs))) : Back.next(_,m)
  Back.body(kind(error),lim,text(xs),b,m,room,cap,legal,payload_read(error,xs,lim,proof),I.concat(C.notices.enc(values(xs)),text(xs),lim,pieces,space,cap))
