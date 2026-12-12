import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./blob-prefix-proof.bend as Blob
import ./trace-buffer-proof.bend as B
import ./trace-invariant-proof.bend as I
import ./trace-feed-proof.bend as Feed
import ./trace-poll-proof.bend as Poll
import ./feed-entry-proof.bend as F
import ./state-view-proof.bend as V
import ./stream-trace.bend as T
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Admissible(trace: T.Trace,+limit: Nat) -> Type:
  match trace:
    case T.FeedChunk{n,t,tail}: B.Valid<n,t,limit> & Admissible(tail,limit)
    case T.PollReply{tail}: Admissible(tail,limit)
    case T.FinalPoll{}: Unit

def repacked(+n: U32,+t: Tree.Tree<U32>,+limit: Nat,v: B.Valid<n,t,limit>,fits: N.le(limit,L.pow2(32n))) ->
    {Bytes.from_string(B.Text(n,t)) == D.Buf(n,t) : Bytes.Bytes}:
  B.Valid{ca,sa} = v
  Hub.repack(n,t,ca,limit,sa,fits)

def bytes_same(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+limit: Nat,va: B.Valid<old,a,limit>,vb: B.Valid<len,b,limit>,
    +fits: N.le(limit,L.pow2(32n)),text: {B.Text(old,a) == B.Text(len,b) : String}) -> {D.Buf(old,a) == D.Buf(len,b) : Bytes.Bytes}:
  -p = D.Buf(old,a)
  -q = D.Buf(len,b)
  -x = Bytes.from_string(B.Text(old,a))
  -y = Bytes.from_string(B.Text(len,b))
  Equal.trans(Bytes.Bytes,p,x,q,Equal.sym(Bytes.Bytes,x,p,repacked(old,a,limit,va,fits)),
    Equal.trans(Bytes.Bytes,x,y,q,Equal.cong(String,Bytes.Bytes,s => Bytes.from_string(s),B.Text(old,a),B.Text(len,b),text),
      repacked(len,b,limit,vb,fits)))

def final_at(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+pos: U32,+s: V.State,+q: V.State,
    bytes: {D.Buf(old,a) == D.Buf(len,b) : Bytes.Bytes},same: I.Same(s,q,len,b)) ->
    {T.result(R.next(I.Reader(s,old,a,pos))) == T.result(R.next(I.Reader(q,len,b,pos))) : R.Next}:
  -lhs = R.next(I.Reader(s,old,a,pos))
  -rhs = R.next(I.Reader(s,len,b,pos))
  -r = R.next(I.Reader(q,len,b,pos))
  -u = I.Run(s,len,b)
  -v = I.Run(q,len,b)
  Equal.cong(R.Reader & R.Next,R.Next,T.result,lhs,r,
    Equal.trans(R.Reader & R.Next,lhs,rhs,r,
      Equal.cong(Bytes.Bytes,R.Reader & R.Next,x => R.next(R.Reader{x,pos,V.state(s)}),D.Buf(old,a),D.Buf(len,b),bytes),
      Equal.cong(Bytes.Bytes & R.St,R.Reader & R.Next,x => R.next.of(pos,x),u,v,same)))

def final(-a: R.Reader,-b: R.Reader,+limit: Nat,fits: N.le(limit,L.pow2(32n)),h: I.Aligned<a,b,"",limit>) -> T.agrees(T.FinalPoll{},a,b):
  match h:
    case I.Aligned{+old,+x,+len,+y,+pos,+s,+q,ea,eb,va,vb,inside,pa,pb,joined,same}:
      +p = B.Text(old,x)
      +r = B.Text(len,y)
      txt : {p == r : String} = Equal.sym(String,r,p,Equal.trans(String,r,p ++ "",p,joined,Packed.append_nil(p)))
      %Equal.sym(R.Reader,a,I.Reader(s,old,x,pos),ea) : {T.result(R.next(_)) == T.result(R.next(b)) : R.Next}
      %Equal.sym(R.Reader,b,I.Reader(q,len,y,pos),eb) : {T.result(R.next(I.Reader(s,old,x,pos))) == T.result(R.next(_)) : R.Next}
      final_at(old,x,len,y,pos,s,q,bytes_same(old,x,len,y,limit,va,vb,fits,txt),same)

def run(trace: T.Trace,-a: R.Reader,-b: R.Reader,+limit: Nat,+w: U32,+at_width: {w == 4294967295 : U32},
    +fits: N.le(limit,L.pow2(32n)),+width: N.lt(2n,limit),domain: Admissible(trace,limit),
    h: I.Aligned<a,b,T.unseen(trace),limit>) -> T.agrees(trace,a,b):
  match trace:
    case T.FeedChunk{+n,+t,+tail}:
      (valid,more) = domain
      run(tail,R.feed(a,D.Buf(n,t)),T.compact(b),limit,w,at_width,fits,width,more,
        Feed.feed(a,b,n,t,T.unseen(tail),limit,w,at_width,fits,width,valid,h))
    case T.PollReply{+tail}:
      Poll.poll(tail,a,b,limit,fits,width,h,r => q => rel => run(tail,r,q,limit,w,at_width,fits,width,domain,rel))
    case T.FinalPoll{}: final(a,b,limit,fits,h)

def initial(+trace: T.Trace,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,vb: B.Valid<len,a,limit>,
    empty: N.lt(3n,limit),joined: {B.Text(len,a) == T.unseen(trace) : String}) ->
    I.Aligned<R.reader(),I.Reader(V.Head{0,Nil{}},len,a,0),T.unseen(trace),limit>:
  +s : V.State = V.Head{0,Nil{}}
  I.aligned(0,Tree.Leaf{0},len,a,0,s,s,T.unseen(trace),limit,B.Valid{{==},empty},vb,{==},I.head(0,0,{==}),I.head(0,len,N.zero_le(U32.to_nat(len))),joined,{==})

def once_at(+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+valid: B.Valid<len,a,limit>,+fits: N.le(limit,L.pow2(32n)),
    packed: Blob.Extension<0,Tree.Leaf{0},U32.add(0,len),Packed.append(0,Tree.Leaf{0},len,a),B.Text(len,a),limit>) ->
    {R.feed(R.reader(),D.Buf(len,a)) == R.Reader{D.Buf(len,a),0,R.SHead{0,Nil{}}} : R.Reader}:
  Blob.Extension{ca,cb,sa,sb,room,grows,log} = packed
  +len1 = U32.add(0,len)
  +a1 = Packed.append(0,Tree.Leaf{0},len,a)
  +start : V.State = V.Head{0,Nil{}}
  -r = I.Reader(start,len1,a1,0)
  -q = I.Reader(start,len,a,0)
  Equal.trans(R.Reader,R.feed(R.reader(),D.Buf(len,a)),r,q,F.packed(0,Tree.Leaf{0},len,a,start),
    Equal.cong(Bytes.Bytes,R.Reader,x => R.Reader{x,0,R.SHead{0,Nil{}}},D.Buf(len1,a1),D.Buf(len,a),
      bytes_same(len1,a1,len,a,limit,B.Valid{cb,sb},valid,fits,log)))

def once(+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+valid: B.Valid<len,a,limit>,+fits: N.le(limit,L.pow2(32n)),empty: N.lt(3n,limit)) ->
    {R.feed(R.reader(),D.Buf(len,a)) == R.Reader{D.Buf(len,a),0,R.SHead{0,Nil{}}} : R.Reader}:
  +p = B.Text(len,a)
  once_at(len,a,limit,valid,fits,B.append(0,Tree.Leaf{0},len,a,len,a,"",limit,B.Valid{{==},empty},valid,valid,fits,
    Equal.sym(String,p ++ "",p,Packed.append_nil(p))))

def chunking(+trace: T.Trace,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+valid: B.Valid<len,a,limit>,domain: Admissible(trace,limit),
    +fits: N.le(limit,L.pow2(32n)),+empty: N.lt(3n,limit),joined: {B.Text(len,a) == T.unseen(trace) : String}) ->
    T.agrees(trace,R.reader(),R.feed(R.reader(),D.Buf(len,a))):
  %Equal.sym(R.Reader,R.feed(R.reader(),D.Buf(len,a)),I.Reader(V.Head{0,Nil{}},len,a,0),once(len,a,limit,valid,fits,empty)) :
    T.agrees(trace,R.reader(),_)
  run(trace,R.reader(),I.Reader(V.Head{0,Nil{}},len,a,0),limit,4294967295,{==},fits,
    N.lt_of_le_of_lt(2n,3n,limit,{==},empty),domain,initial(trace,len,a,limit,valid,empty,joined))
