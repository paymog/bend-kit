import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-compose-proof.bend as Cursor
import ./decode-fields-proof.bend as D
import ./back-body-image-proof.bend as Body
import ./back-rebuild-proof.bend as Rebuild
import ./frame-classify-proof.bend as Class
import ./frame-header-proof.bend as H
import ./frame-next-proof.bend as Next
import ./frame-prefix-proof.bend as Prefix
import ./frame-span-proof.bend as Span
import ./octet-window-proof.bend as Oct
import ./cut-proof.bend as Cut
import ../bits/field-proof.bend as Bits
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import ../lemmas/perfect.bend as NatProof
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Bodies(+lim: Nat) -> Type:
  @+tag: U32 -> @+l: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+e: U32 -> @+pos: U32 -> @+p: String ->
  {B.b8(tag) == tag : U32} -> K.Store<l,t,lim> -> K.Span<l,t,i,e,p> -> N.lt(Nat.add(String.length(p),3n),lim) -> Body.Rebuilt<tag,l,t,i,e,pos,p,lim>

type FrameReceipt<-l: U32,-t: T.Tree<U32>,-i: U32,-read: C.Reader & C.Next,-encode: C.Back -> B.Bytes> is Type:
  Waiting{next: {read == (Next.reader(l,t,i),C.Want{}) : C.Reader & C.Next}}
  Rejected{reader: C.Reader,next: {read == (reader,C.Bad{}) : C.Reader & C.Next}}
  Replayed{end: U32,m: C.Back,next: {read == (Next.reader(l,t,end),C.Got{m}) : C.Reader & C.Next},
    wire: {B.slice(K.bytes(l,t),i,U32.sub(end,i)) == (K.bytes(l,t),encode(m)) : B.Bytes & B.Bytes}}

def Receipt(+l: U32,+t: T.Tree<U32>,+i: U32) -> Type:
  FrameReceipt<l,t,i,C.next(Next.reader(l,t,i)),C.encode.back>

def result(+l: U32,+t: T.Tree<U32>,+i: U32,+end: U32,r: Rebuild.Complete<l,t,i,end,U32.sub(end,i)>) -> Receipt(l,t,i):
  match r:
    case Rebuild.Rejected{rd,bad}: Rejected{rd,bad}
    case Rebuild.Exact{m,next,wire}:
      +n = U32.sub(end,i)
      -b = K.bytes(Cut.count(l,i,n),Cut.tree(l,t,i,n))
      Replayed{end,m,next,(%Equal.sym(B.Bytes,C.encode.back(m),b,wire) : {B.slice(K.bytes(l,t),i,n) == (K.bytes(l,t),_) : B.Bytes & B.Bytes}; Hub.slice_bridge(l,t,i,n))}

def span_room(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>) ->
  N.lt(Nat.add(String.length(s),3n),lim):
  K.Store{_,bound,_} = store
  K.Span{edge,loaded,_} = span
  +n = String.length(s)
  +z = U32.to_nat(l)
  +k = U32.to_nat(i)
  +fit = K.size_fit(i,e,l,n,n,edge,loaded,N.le_refl(n))
  +le = N.le_trans(n,Nat.add(k,n),z,N.le_add_left(n,k),fit)
  N.lt_of_le_of_lt(Nat.add(n,3n),Nat.add(z,3n),lim,N.add_le_add_right(n,z,3n,le),bound)

def frame_width(+h: H.Header,+body: String) -> {String.length(H.text(h) ++ body) == Nat.add(5n,String.length(body)) : Nat}:
  %H.wide(h) : {String.length(H.text(h) ++ body) == Nat.add(_,String.length(body)) : Nat}
  P.length_append(H.text(h),body)

def frame_room(+h: H.Header,+body: String,+lim: Nat,room: N.lt(Nat.add(String.length(H.text(h) ++ body),3n),lim)) ->
  N.lt(Nat.add(String.length(body),8n),lim):
  +n = String.length(body)
  %N.add_assoc(n,5n,3n) : N.lt(_,lim)
  %N.add_comm(5n,n) : N.lt(Nat.add(_,3n),lim)
  %frame_width(h,body) : N.lt(Nat.add(_,3n),lim)
  room

def frame_end(+h: H.Header,+l: U32,+t: T.Tree<U32>,+i: U32,+p: String,+q: String,
  all: K.Span<l,t,i,l,H.text(h) ++ (p ++ q)>,payload: K.Span<l,t,U32.add(i,5),Next.edge(i,H.size(h)),p>) ->
  {U32.to_nat(Next.edge(i,H.size(h))) == Nat.add(U32.to_nat(i),String.length(H.text(h) ++ p)) : Nat}:
  K.Span{a,b,_} = all
  K.Span{edge,_,_} = payload
  +x = U32.to_nat(i)
  +n = String.length(p)
  +at = Span.move(l,i,5,K.size_fit(i,l,l,5n,String.length(H.text(h) ++ (p ++ q)),a,b,H.room(H.text(h),p ++ q,5n,H.wide(h))))
  +end = U32.to_nat(Next.edge(i,H.size(h)))
  +y = U32.to_nat(U32.add(i,5))
  +len = String.length(H.text(h) ++ p)
  Equal.trans(Nat,end,Nat.add(y,n),Nat.add(x,len),edge,
    Equal.trans(Nat,Nat.add(y,n),Nat.add(Nat.add(x,5n),n),Nat.add(x,len),Equal.cong(Nat,Nat,z => Nat.add(z,n),y,Nat.add(x,5n),at),
      Equal.trans(Nat,Nat.add(Nat.add(x,5n),n),Nat.add(x,Nat.add(5n,n)),Nat.add(x,len),N.add_assoc(x,5n,n),
        Equal.cong(Nat,Nat,z => Nat.add(x,z),Nat.add(5n,n),len,Equal.sym(Nat,len,Nat.add(5n,n),frame_width(h,p))))))

def tag_octet(+h: H.Header,+p: String,octets: Oct.Octets(H.text(h) ++ p)) -> {B.b8(H.wire_tag(h)) == H.wire_tag(h) : U32}:
  (tag,_) = octets
  %Equal.sym(U32,H.wire_tag(h),H.tag(h),Bits.u32_zero_or(H.tag(h))) : {B.b8(_) == _ : U32}
  tag

def completed(+h: H.Header,+l: U32,+t: T.Tree<U32>,+i: U32,+p: String,+q: String,+lim: Nat,
  +store: K.Store<l,t,lim>,+cap: N.le(lim,L.pow2(32n)),+span: K.Span<l,t,i,l,H.text(h) ++ (p ++ q)>,
  +width: {U32.to_nat(H.size(h)) == Nat.add(4n,String.length(p)) : Nat},legal: {H.legal(H.size(h)) == True{} : Bool},
  parts: Span.Parts<l,t,i,H.size(h),p,q>,bodies: Bodies(lim)) -> Receipt(l,t,i):
  Span.Parts{fits,+payload,_} = parts
  +end = Next.edge(i,H.size(h))
  +raw = H.text(h) ++ p
  +n = U32.sub(end,i)
  +all = D.transport(l,t,i,l,H.text(h) ++ (p ++ q),raw ++ q,Equal.sym(String,raw ++ q,H.text(h) ++ (p ++ q),P.append_assoc(H.text(h),p,q)),span)
  +used = Span.subspan(l,t,i,end,raw,q,frame_end(h,l,t,i,p,q,span,payload),all)
  +dist = Cursor.left_width(l,t,i,end,raw,used)
  +octets = Oct.window(l,t,i,end,raw,used)
  result(l,t,i,end,Rebuild.complete(h,l,t,i,n,lim,p,q,store,all,Equal.sym(Nat,U32.to_nat(n),String.length(raw),dist),
    frame_room(h,p,lim,span_room(l,t,i,end,raw,lim,store,used)),cap,width,octets,
    Next.whole(h,l,t,i,C.next(Next.reader(l,t,i)),H.dispatch(h,l,t,i,p ++ q,lim,store,span),legal,fits),
    bodies(H.wire_tag(h),l,t,U32.add(i,5),end,i,p,tag_octet(h,p,octets),store,payload,span_room(l,t,U32.add(i,5),end,p,lim,store,payload))))

def payload(+h: H.Header,+l: U32,+t: T.Tree<U32>,+i: U32,+s: String,+lim: Nat,
  +store: K.Store<l,t,lim>,cap: N.le(lim,L.pow2(32n)),span: K.Span<l,t,i,l,H.text(h) ++ s>,
  +legal: {H.legal(H.size(h)) == True{} : Bool},fit: N.le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s))),bodies: Bodies(lim)) -> Receipt(l,t,i):
  +word = U32.to_nat(H.size(h))
  +k = Nat.sub(word,4n)
  +lo = Prefix.min_size(H.size(h),legal)
  +p = String.take(s,k)
  +q = String.drop(s,k)
  +w = Equal.sym(Nat,Nat.add(4n,k),word,NatProof.add_sub(4n,word,lo))
  +width : {word == Nat.add(4n,String.length(p)) : Nat} = (
    %Equal.sym(Nat,String.length(p),k,Prefix.cut_length(s,k,Prefix.body_length(word,s,lo,fit))) : {word == Nat.add(4n,_) : Nat}; w)
  +view = D.transport(l,t,i,l,H.text(h) ++ s,H.text(h) ++ (p ++ q),
    Equal.cong(String,String,r => H.text(h) ++ r,s,p ++ q,Equal.sym(String,p ++ q,s,Prefix.split(s,k))),span)
  completed(h,l,t,i,p,q,lim,store,cap,view,width,legal,Span.parts(h,l,t,i,p,q,view,width),bodies)

def fit_frame(fits: Bool,+h: H.Header,+l: U32,+t: T.Tree<U32>,+i: U32,+s: String,+lim: Nat,
  store: K.Store<l,t,lim>,cap: N.le(lim,L.pow2(32n)),span: K.Span<l,t,i,l,H.text(h) ++ s>,
  legal: {H.legal(H.size(h)) == True{} : Bool},eq: {Nat.is_le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s))) == fits : Bool},bodies: Bodies(lim)) -> Receipt(l,t,i):
  match fits:
    case True{}: payload(h,l,t,i,s,lim,store,cap,span,legal,eq,bodies)
    case False{}:
      Waiting{Prefix.waiting_body(h,l,t,i,s,lim,legal,N.lt_of_not_le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s)),eq),store,span)}

def legal_frame(legal: Bool,+h: H.Header,+l: U32,+t: T.Tree<U32>,+i: U32,+s: String,+lim: Nat,
  store: K.Store<l,t,lim>,cap: N.le(lim,L.pow2(32n)),+span: K.Span<l,t,i,l,H.text(h) ++ s>,
  eq: {H.legal(H.size(h)) == legal : Bool},bodies: Bodies(lim)) -> Receipt(l,t,i):
  match legal:
    case True{}: fit_frame(Nat.is_le(U32.to_nat(H.size(h)),Nat.add(4n,String.length(s))),h,l,t,i,s,lim,store,cap,span,eq,{==},bodies)
    case False{}:
      Rejected{Next.reader(l,t,i),Class.invalid(h,l,t,i,C.next(Next.reader(l,t,i)),H.dispatch(h,l,t,i,s,lim,store,span),eq)}

def header(+l: U32,+t: T.Tree<U32>,+i: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,cap: N.le(lim,L.pow2(32n)),span: K.Span<l,t,i,l,s>,
  head: Class.HeaderOf<s>,bodies: Bodies(lim)) -> Receipt(l,t,i):
  match head:
    case Class.Partial{short}: Waiting{Class.short_header(l,t,i,s,span,short)}
    case Class.Full{+h,+rest,eq}: legal_frame(H.legal(H.size(h)),h,l,t,i,rest,lim,store,cap,D.transport(l,t,i,l,s,H.text(h) ++ rest,eq,span),{==},bodies)

def classify(+l: U32,+t: T.Tree<U32>,+i: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,cap: N.le(lim,L.pow2(32n)),span: K.Span<l,t,i,l,s>,
  bodies: Bodies(lim)) -> Receipt(l,t,i):
  header(l,t,i,s,lim,store,cap,span,Class.classify(s),bodies)
