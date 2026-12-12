import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./decoder-entry-proof.bend as E
import ./blob-prefix-proof.bend as Blob
import ./poll-stream-proof.bend as P
import ./transition-rebase-proof.bend as Step
import ./trace-invariant-proof.bend as I
import ./trace-buffer-proof.bend as B
import ./state-view-proof.bend as V
import ./stream-trace.bend as T
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def suffix(t: String) -> D.Suffix<t>:
  match t:
    case SNil{}: D.EmptySuffix{{==}}
    case SCon{c,tail}: D.NonemptySuffix{String.length(tail),{==}}

def native_next(+q: V.State,+pos: U32,+len: U32,+a: Tree.Tree<U32>,-state: Bytes.Bytes & R.St,
    at: {I.Run(q,len,a) == state : Bytes.Bytes & R.St}) ->
    {R.next(I.Reader(q,len,a,pos)) == R.next.of(pos,state) : R.Reader & R.Next}:
  Equal.cong(Bytes.Bytes & R.St,R.Reader & R.Next,v => R.next.of(pos,v),I.Run(q,len,a),state,at)

def continued(+trace: T.Trace,+limit: Nat,-obs: R.Reader & R.Next,full: R.Reader,
    go: @a: R.Reader -> @b: R.Reader -> I.Aligned<a,b,T.unseen(trace),limit> -> T.agrees(trace,a,b),
    actual: R.Reader,at: {obs == (actual,R.Want{}) : R.Reader & R.Next},h: I.Aligned<actual,full,T.unseen(trace),limit>) ->
    T.poll((r => q => T.agrees(trace,r,q)),obs,full):
  %Equal.sym(R.Reader & R.Next,obs,(actual,R.Want{}),at) : T.poll((r => q => T.agrees(trace,r,q)),_,full)
  go(actual,full,h)

def matched(+trace: T.Trace,+limit: Nat,-obs: R.Reader & R.Next,-full: R.Reader,
    go: @a: R.Reader -> @b: R.Reader -> I.Aligned<a,b,T.unseen(trace),limit> -> T.agrees(trace,a,b),
    actual: R.Reader,oracle: R.Reader,-next: R.Next,
    at: {obs == (actual,next) : R.Reader & R.Next},ref: {R.next(full) == (oracle,next) : R.Reader & R.Next},
    h: I.Aligned<actual,oracle,T.unseen(trace),limit>,
    step: {T.poll((r => q => T.agrees(trace,r,q)),(actual,next),full) ==
      T.accept((r => q => T.agrees(trace,r,q)),actual,next,R.next(full)) : Type}) ->
    T.poll((r => q => T.agrees(trace,r,q)),obs,full):
  %Equal.sym(R.Reader & R.Next,obs,(actual,next),at) : T.poll((r => q => T.agrees(trace,r,q)),_,full)
  %Equal.sym(Type,T.poll((r => q => T.agrees(trace,r,q)),(actual,next),full),
    T.accept((r => q => T.agrees(trace,r,q)),actual,next,R.next(full)),step) : _
  %Equal.sym(R.Reader & R.Next,R.next(full),(oracle,next),ref) : T.accept((r => q => T.agrees(trace,r,q)),actual,next,_)
  ({==},go(actual,oracle,h))

def got_aligned(+v: V.Values,+cut: U32,+end: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    va: B.Valid<old,a,limit>,vb: B.Valid<len,b,limit>,cursor: Step.Cursor<end,old,cut>,grow: N.le(U32.to_nat(old),U32.to_nat(len)),
    joined: {B.Text(len,b) == B.Text(old,a) ++ tail : String}) ->
    I.Aligned<I.Reader(V.Head{end,Nil{}},old,a,end),I.Reader(V.Head{end,Nil{}},len,b,end),tail,limit>:
  Step.Cursor{lo,+hi} = cursor
  +h : V.State = V.Head{end,Nil{}}
  +whole = N.le_trans(U32.to_nat(end),U32.to_nat(old),U32.to_nat(len),hi,grow)
  I.aligned(old,a,len,b,end,h,h,tail,limit,va,vb,hi,I.head(end,old,hi),I.head(end,len,whole),joined,{==})

def at(+trace: T.Trace,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+pos: U32,+s: V.State,+q: V.State,+limit: Nat,
    va: B.Valid<old,a,limit>,vb: B.Valid<len,b,limit>,inside: N.le(U32.to_nat(pos),U32.to_nat(old)),pq: I.Phase<q,len,pos>,
    joined: {B.Text(len,b) == B.Text(old,a) ++ T.unseen(trace) : String},+same: I.Same(s,q,len,b),grow: N.le(U32.to_nat(old),U32.to_nat(len)),
    go: @a: R.Reader -> @b: R.Reader -> I.Aligned<a,b,T.unseen(trace),limit> -> T.agrees(trace,a,b),
    w: P.PollResult<D.Buf(old,a),D.Buf(len,b),R.next(I.Reader(s,old,a,pos)),I.Run(s,len,b),old,pos,E.next_fuel(len)>) ->
    T.poll((r => u => T.agrees(trace,r,u)),R.next(I.Reader(s,old,a,pos)),I.Reader(q,len,b,pos)):
  match w:
    case P.PollPending{+v,exact,replay,ready,depth,live}:
      full = I.Reader(q,len,b,pos)
      actual = I.Reader(v,old,a,pos)
      continued(trace,limit,R.next(I.Reader(s,old,a,pos)),full,go,actual,exact,
        I.aligned(old,a,len,b,pos,v,q,T.unseen(trace),limit,va,vb,inside,I.Phase{ready,depth,live},pq,joined,
          Equal.trans(Bytes.Bytes & R.St,I.Run(v,len,b),I.Run(s,len,b),I.Run(q,len,b),
            Equal.sym(Bytes.Bytes & R.St,I.Run(s,len,b),I.Run(v,len,b),replay),same)))
    case P.PollReply{+v,+end,exact,oracle,cursor}:
      +h : V.State = V.Head{end,Nil{}}
      -full = I.Reader(q,len,b,pos)
      -state : Bytes.Bytes & R.St = (D.Buf(len,b),R.SOk{V.value(v),end})
      actual = I.Reader(h,old,a,end)
      rest = I.Reader(h,len,b,end)
      matched(trace,limit,R.next(I.Reader(s,old,a,pos)),full,go,actual,rest,R.Got{V.value(v)},exact,
        native_next(q,pos,len,b,state,Equal.trans(Bytes.Bytes & R.St,I.Run(q,len,b),I.Run(s,len,b),state,
          Equal.sym(Bytes.Bytes & R.St,I.Run(s,len,b),I.Run(q,len,b),same),oracle)),
        got_aligned(v,pos,end,old,a,len,b,T.unseen(trace),limit,va,vb,cursor,grow,joined),{==})
    case P.PollRejected{exact,oracle}:
      -full = I.Reader(q,len,b,pos)
      actual = I.Reader(V.BadState{},old,a,pos)
      rest = I.Reader(V.BadState{},len,b,pos)
      matched(trace,limit,R.next(I.Reader(s,old,a,pos)),full,go,actual,rest,R.Broken{},exact,
        Equal.trans(R.Reader & R.Next,R.next(full),R.next.of(pos,I.Run(s,len,b)),(rest,R.Broken{}),
          native_next(q,pos,len,b,I.Run(s,len,b),Equal.sym(Bytes.Bytes & R.St,I.Run(s,len,b),I.Run(q,len,b),same)),oracle),
        I.aligned(old,a,len,b,pos,V.BadState{},V.BadState{},T.unseen(trace),limit,va,vb,inside,I.bad(old,pos),I.bad(len,pos),joined,{==}),{==})

def poll(+trace: T.Trace,-actual: R.Reader,-full: R.Reader,+limit: Nat,
    +fits: N.le(limit,L.pow2(32n)),+width: N.lt(2n,limit),h: I.Aligned<actual,full,T.unseen(trace),limit>,
    go: @a: R.Reader -> @b: R.Reader -> I.Aligned<a,b,T.unseen(trace),limit> -> T.agrees(trace,a,b)) ->
    T.poll((r => q => T.agrees(trace,r,q)),R.next(actual),full):
  match h:
    case I.Aligned{+old,+a,+len,+b,+pos,+s,+q,ea,eb,+va,+vb,inside,pa,pq,+joined,same}:
      I.Phase{ready,depth,live} = pa
      +tail = T.unseen(trace)
      +env = B.extension(old,a,len,b,tail,limit,va,vb,fits,joined)
      %Equal.sym(R.Reader,actual,I.Reader(s,old,a,pos),ea) : T.poll((r => u => T.agrees(trace,r,u)),R.next(_),full)
      %Equal.sym(R.Reader,full,I.Reader(q,len,b,pos),eb) : T.poll((r => u => T.agrees(trace,r,u)),R.next(I.Reader(s,old,a,pos)),_)
      at(trace,old,a,len,b,pos,s,q,limit,va,vb,inside,pq,joined,same,Blob.increasing(old,a,len,b,tail,limit,env),go,
        P.next(s,old,a,len,b,pos,tail,limit,env,width,suffix(tail),ready,depth,I.live(s,live)))