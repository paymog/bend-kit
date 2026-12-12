import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./transition-rebase-proof.bend as Step
import ./transition-invariant-proof.bend as Inv
import ./step-progress-proof.bend as P
import ./driver-rebase-proof.bend as Driver
import ./item-prefix-proof.bend as Item
import ./blob-rebase-proof.bend as Compact
import ./blob-prefix-proof.bend as Blob
import ./payload-prefix-proof.bend as Payload
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def body_after(+i: U32,+n: U32,+len: U32,+cut: U32,
    start: N.le(U32.to_nat(cut),U32.to_nat(i)),
    +room: N.le(Nat.add(Nat.add(U32.to_nat(i),U32.to_nat(n)),2n),U32.to_nat(len))) ->
    Step.Cursor<U32.add(U32.add(i,n),2),len,cut> & N.le(Nat.add(U32.to_nat(i),2n),U32.to_nat(U32.add(U32.add(i,n),2))):
  +x = U32.to_nat(i)
  +y = U32.to_nat(n)
  +p = Nat.add(x,y)
  +k = U32.to_nat(cut)
  +m = U32.to_nat(len)
  +end = U32.add(i,n)
  +mid = Blob.add_bounded(i,n,len,Driver.body_room(i,n,len,room))
  +bound : N.le(Nat.add(U32.to_nat(end),U32.to_nat(2)),m) = (
    %Equal.sym(Nat,U32.to_nat(end),p,mid) : N.le(Nat.add(_,U32.to_nat(2)),m)
    room)
  +after = U32.add(end,2)
  +next = Blob.add_bounded(end,2,len,bound)
  +lower : N.le(k,U32.to_nat(after)) = (
    %Equal.sym(Nat,U32.to_nat(after),Nat.add(U32.to_nat(end),U32.to_nat(2)),next) : N.le(k,_)
    %Equal.sym(Nat,U32.to_nat(end),p,mid) : N.le(k,Nat.add(_,U32.to_nat(2)))
    N.le_trans(k,x,Nat.add(p,2n),start,N.le_trans(x,p,Nat.add(p,2n),N.le_add_right(x,y),N.le_add_right(p,2n))))
  +upper : N.le(U32.to_nat(after),m) =
    (%Equal.sym(Nat,U32.to_nat(after),Nat.add(U32.to_nat(end),U32.to_nat(2)),next) : N.le(_,m); bound)
  +advance : N.le(Nat.add(x,2n),U32.to_nat(after)) = (
    %Equal.sym(Nat,U32.to_nat(after),Nat.add(U32.to_nat(end),U32.to_nat(2)),next) : N.le(Nat.add(x,2n),_)
    %Equal.sym(Nat,U32.to_nat(end),p,mid) : N.le(Nat.add(x,2n),Nat.add(_,U32.to_nat(2)))
    N.add_le_add_right(x,p,2n,N.le_add_right(x,y)))
  (Step.Cursor{lower,upper},advance)

def scalar(+kind: U32,+i: U32,+n: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    after: Step.Cursor<U32.add(U32.add(i,n),2),len,cut> & N.le(Nat.add(U32.to_nat(i),2n),U32.to_nat(U32.add(U32.add(i,n),2)))) ->
    P.Edge(R.blob.done(kind,U32.add(U32.add(i,n),2),stack,Bytes.slice(D.Buf(len,a),i,n)),len,a,cut,stack,Nat.add(U32.to_nat(i),2n)):
  (cursor,advance) = after
  +last = U32.add(U32.add(i,n),2)
  -payload = Bytes.snd(Bytes.slice(D.Buf(len,a),i,n))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,a),i,n),(D.Buf(len,a),payload),Payload.slice_pair(i,n,len,a)) :
    P.Edge(R.blob.done(kind,last,stack,_),len,a,cut,stack,Nat.add(U32.to_nat(i),2n))
  P.given(R.SDone{R.blob.mk(kind,Bytes.snd(Bytes.slice(D.Buf(len,a),i,n))),last,stack},len,a,cut,stack,Nat.add(U32.to_nat(i),2n),cursor,(advance,{==}))

def verb_ok(ok: Bool,+i: U32,+n: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    after: Step.Cursor<U32.add(U32.add(i,n),2),len,cut> & N.le(Nat.add(U32.to_nat(i),2n),U32.to_nat(U32.add(U32.add(i,n),2)))) ->
    P.Edge(R.verb.ok(ok,n,i,stack,D.Buf(len,a)),len,a,cut,stack,Nat.add(U32.to_nat(i),2n)):
  match ok:
    case False{}: P.given(R.SBad{},len,a,cut,stack,Nat.add(U32.to_nat(i),2n),Unit{},Unit{})
    case True{}:
      (cursor,advance) = after
      -f = Bytes.snd(Bytes.slice(D.Buf(len,a),i,3))
      -p = Bytes.snd(Bytes.slice(D.Buf(len,a),U32.add(i,4),U32.sub(n,4)))
      +end = U32.add(U32.add(i,n),2)
      %Equal.sym(Bytes.Bytes & R.St,R.verb.fmt(n,i,stack,Bytes.slice(D.Buf(len,a),i,3)),
        (D.Buf(len,a),R.SDone{R.Verbatim{f,p},end,stack}),Item.verb_parts(len,a,n,i,stack)) : P.Edge(_,len,a,cut,stack,Nat.add(U32.to_nat(i),2n))
      P.given(R.SDone{R.Verbatim{Bytes.snd(Bytes.slice(D.Buf(len,a),i,3)),
        Bytes.snd(Bytes.slice(D.Buf(len,a),U32.add(i,4),U32.sub(n,4)))},end,stack},len,a,cut,stack,Nat.add(U32.to_nat(i),2n),cursor,(advance,{==}))

def verb(wide: Bool,+i: U32,+n: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    enough: {U32.is_le(4,n) == wide : Bool},body: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len)),
    after: Step.Cursor<U32.add(U32.add(i,n),2),len,cut> & N.le(Nat.add(U32.to_nat(i),2n),U32.to_nat(U32.add(U32.add(i,n),2)))) ->
    P.Edge(R.verb.len(wide,n,i,stack,D.Buf(len,a)),len,a,cut,stack,Nat.add(U32.to_nat(i),2n)):
  match wide:
    case False{}: P.given(R.SBad{},len,a,cut,stack,Nat.add(U32.to_nat(i),2n),Unit{},Unit{})
    case True{}:
      +at = U32.add(i,3)
      +fit : N.le(4n,U32.to_nat(n)) = (%L.u32_is_le_nat(4,n) : {_ == True{} : Bool}; enough)
      +fmt = Compact.verb_room(i,n,len,fit,body)
      +pos = Blob.add_bounded(i,3,len,Compact.colon_room(i,len,fmt))
      +inside = Compact.inside_colon(i,len,fmt,pos)
      +byte = Packed.peek(a,at)
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,a),at),(D.Buf(len,a),byte),Item.byte_pair(len,a,at,inside)) :
        P.Edge(R.verb.colon(n,i,stack,_),len,a,cut,stack,Nat.add(U32.to_nat(i),2n))
      verb_ok(U32.is_eq(byte,58),i,n,len,a,cut,stack,after)

def complete(ok: Bool,+kind: Item.BlobKind,+i: U32,+n: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    +start: N.le(U32.to_nat(cut),U32.to_nat(i)),+room: N.le(Nat.add(Nat.add(U32.to_nat(i),U32.to_nat(n)),2n),U32.to_nat(len))) ->
    P.Edge(R.blob.crlf(Item.blob_tag(kind),n,i,stack,(D.Buf(len,a),ok)),len,a,cut,stack,Nat.add(U32.to_nat(i),2n)):
  match ok kind:
    case False{} _: P.given(R.SBad{},len,a,cut,stack,Nat.add(U32.to_nat(i),2n),Unit{},Unit{})
    case True{} Item.BulkKind{}: scalar(0,i,n,len,a,cut,stack,body_after(i,n,len,cut,start,room))
    case True{} Item.ErrorKind{}: scalar(1,i,n,len,a,cut,stack,body_after(i,n,len,cut,start,room))
    case True{} Item.VerbatimKind{}: verb(U32.is_le(4,n),i,n,len,a,cut,stack,{==},Driver.body_room(i,n,len,room),body_after(i,n,len,cut,start,room))

def fit(ready: Bool,+kind: Item.BlobKind,+i: U32,+n: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    cursor: Step.Cursor<i,len,cut>,+safe: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n)),
    test: {Bytes.fits(len,i,U32.add(n,2)) == ready : Bool}) ->
    P.Edge(R.blob.fit(ready,Item.blob_tag(kind),n,i,stack,D.Buf(len,a)),len,a,cut,stack,Nat.add(U32.to_nat(i),2n)):
  match ready:
    case False{}:
      P.given(R.SWait{R.SBlob{Item.blob_tag(kind),n,i,stack}},len,a,cut,stack,Nat.add(U32.to_nat(i),2n),
        Step.BlobReady{kind,{==},safe,cursor},floor => bound => (P.wait_at(i,floor,bound),{==}))
    case True{}:
      Step.Cursor{start,upper} = cursor
      +j = U32.add(i,n)
      +ok = Hub.find_match("\r\n",a,j)
      %Equal.sym(Bytes.Bytes & Bool,R.crlf.at(D.Buf(len,a),j),(D.Buf(len,a),ok),D.crlf_bridge(len,a,j)) :
        P.Edge(R.blob.crlf(Item.blob_tag(kind),n,i,stack,_),len,a,cut,stack,Nat.add(U32.to_nat(i),2n))
      complete(ok,kind,i,n,len,a,cut,stack,start,Driver.fit_room(i,n,len,safe,test))

def blob_edge(+kind: Item.BlobKind,+i: U32,+n: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    cursor: Step.Cursor<i,len,cut>,safe: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n))) ->
    P.Edge(R.blob.room(Item.blob_tag(kind),n,i,stack,Bytes.length(D.Buf(len,a))),len,a,cut,stack,Nat.add(U32.to_nat(i),2n)):
  fit(Bytes.fits(len,i,U32.add(n,2)),kind,i,n,len,a,cut,stack,cursor,safe,{==})

def blob(+kind: Item.BlobKind,+i: U32,+n: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    cursor: Step.Cursor<i,len,cut>,safe: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n))) ->
    Inv.Follows(R.blob.room(Item.blob_tag(kind),n,i,stack,Bytes.length(D.Buf(len,a))),len,a,cut):
  P.forget(R.blob.room(Item.blob_tag(kind),n,i,stack,Bytes.length(D.Buf(len,a))),len,a,cut,stack,Nat.add(U32.to_nat(i),2n),
    blob_edge(kind,i,n,len,a,cut,stack,cursor,safe))
