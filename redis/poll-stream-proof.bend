import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./decoder-entry-proof.bend as E
import ./append-resume-proof.bend as Replay
import ./blob-step-append-proof.bend as Move
import ./blob-prefix-proof.bend as Blob
import ./run-append-proof.bend as A
import ./nonpark-proof.bend as Stop
import ./state-view-proof.bend as View
import ./next-invariant-proof.bend as Next
import ./depth-bound-proof.bend as Depth
import ./transition-rebase-proof.bend as Step
import ./feed-entry-proof.bend as Feed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

# A poll either parks without emitting an event or agrees with the run on all bytes.
type PollResult<-before: Bytes.Bytes,-whole: Bytes.Bytes,-actual: R.Reader & R.Next,-full: Bytes.Bytes & R.St,-old: U32,-cut: U32,-cap: Nat> is Type:
  PollPending{+v: View.State,exact: {actual == (R.Reader{before,cut,View.state(v)},R.Want{}) : R.Reader & R.Next},
    replay: {full == R.run.state(cap,(whole,View.state(v))) : Bytes.Bytes & R.St},
    ready: Step.Ready(View.state(v),old,cut),depth: Depth.DepthBound(View.state(v),cut),phase: Feed.FeedPhase(v)}
  PollReply{+v: View.Values,+end: U32,exact: {actual == (R.Reader{before,end,R.SHead{end,Nil{}}},R.Got{View.value(v)}) : R.Reader & R.Next},
    oracle: {full == (whole,R.SOk{View.value(v),end}) : Bytes.Bytes & R.St},cursor: Step.Cursor<end,old,cut>}
  PollRejected{exact: {actual == (R.Reader{before,cut,R.SBad{}},R.Broken{}) : R.Reader & R.Next},
    oracle: {R.next.of(cut,full) == (R.Reader{whole,cut,R.SBad{}},R.Broken{}) : R.Reader & R.Next}}

def pending(+v: View.State,-before: Bytes.Bytes,whole: Bytes.Bytes,-actual: R.Reader & R.Next,-observed: Bytes.Bytes & R.St,
    -full: Bytes.Bytes & R.St,+old: U32,+cut: U32,+cap: Nat,+at: {observed == (before,View.state(v)) : Bytes.Bytes & R.St},
    waiting: {Move.waiting(View.state(v)) == True{} : Bool},
    first: {actual == (R.Reader{before,cut,View.state(v)},R.Want{}) : R.Reader & R.Next},
    replay: Replay.Continuation<before,whole,observed,full,cap>,ready: Step.Ready(View.state(v),old,cut),
    depth: Depth.DepthBound(View.state(v),cut),phase: Feed.FeedPhase(v)) -> PollResult<before,whole,actual,full,old,cut,cap>:
  PollPending{v,first,Replay.pause_matches(before,whole,observed,full,cap,View.state(v),at,waiting,replay),ready,depth,phase}

def rejected(+v: View.State,-before: Bytes.Bytes,-whole: Bytes.Bytes,-actual: R.Reader & R.Next,-observed: Bytes.Bytes & R.St,
    -full: Bytes.Bytes & R.St,+old: U32,+cut: U32,+cap: Nat,+at: {observed == (before,View.state(v)) : Bytes.Bytes & R.St},
    finished: {Move.waiting(View.state(v)) == False{} : Bool},
    first: {actual == (R.Reader{before,cut,R.SBad{}},R.Broken{}) : R.Reader & R.Next},
    last: {R.next.of(cut,(whole,View.state(v))) == (R.Reader{whole,cut,R.SBad{}},R.Broken{}) : R.Reader & R.Next},
    replay: Replay.Continuation<before,whole,observed,full,cap>) -> PollResult<before,whole,actual,full,old,cut,cap>:
  +eq = Replay.final_matches(before,whole,observed,full,cap,View.state(v),at,finished,replay)
  PollRejected{first,Equal.trans(R.Reader & R.Next,R.next.of(cut,full),R.next.of(cut,(whole,View.state(v))),
    (R.Reader{whole,cut,R.SBad{}},R.Broken{}),Equal.cong(Bytes.Bytes & R.St,R.Reader & R.Next,r => R.next.of(cut,r),full,(whole,View.state(v)),eq),last)}

def result(+v: View.State,-before: Bytes.Bytes,whole: Bytes.Bytes,-actual: R.Reader & R.Next,-observed: Bytes.Bytes & R.St,
    -full: Bytes.Bytes & R.St,+old: U32,+cut: U32,+cap: Nat,+at: {observed == (before,View.state(v)) : Bytes.Bytes & R.St},
    first: {actual == R.next.of(cut,(before,View.state(v))) : R.Reader & R.Next},
    replay: Replay.Continuation<before,whole,observed,full,cap>,ready: Step.Ready(View.state(v),old,cut),
    depth: Depth.DepthBound(View.state(v),cut)) -> PollResult<before,whole,actual,full,old,cut,cap>:
  match v:
    case View.Head{+i,+xs}: pending(View.Head{i,xs},before,whole,actual,observed,full,old,cut,cap,at,{==},first,replay,ready,depth,Unit{})
    case View.Line{+t,+i,+scan,+xs}: pending(View.Line{t,i,scan,xs},before,whole,actual,observed,full,old,cut,cap,at,{==},first,replay,ready,depth,Unit{})
    case View.Blob{+k,+n,+i,+xs}: pending(View.Blob{k,n,i,xs},before,whole,actual,observed,full,old,cut,cap,at,{==},first,replay,ready,depth,Unit{})
    case View.Ok{+value,+end}:
      PollReply{value,end,first,Replay.final_matches(before,whole,observed,full,cap,R.SOk{View.value(value),end},at,{==},replay),ready}
    case View.BadState{}: rejected(View.BadState{},before,whole,actual,observed,full,old,cut,cap,at,{==},first,{==},replay)
    case View.MoreState{}: rejected(View.MoreState{},before,whole,actual,observed,full,old,cut,cap,at,{==},first,{==},replay)
    case View.WaitState{+s}: rejected(View.WaitState{s},before,whole,actual,observed,full,old,cut,cap,at,{==},first,{==},replay)
    case View.DoneState{+value,+i,+xs}: rejected(View.DoneState{value,i,xs},before,whole,actual,observed,full,old,cut,cap,at,{==},first,{==},replay)

def observed(+s: View.State,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,
    w: Next.Observation<R.run.state(E.next_fuel(old),(D.Buf(old,a),View.state(s))),old,a,cut>,
    replay: Replay.Continuation<D.Buf(old,a),D.Buf(len,b),R.run.state(E.next_fuel(old),(D.Buf(old,a),View.state(s))),
      R.run.state(E.next_fuel(len),(D.Buf(len,b),View.state(s))),E.next_fuel(len)>) ->
    PollResult<D.Buf(old,a),D.Buf(len,b),R.next(R.Reader{D.Buf(old,a),cut,View.state(s)}),
      R.run.state(E.next_fuel(len),(D.Buf(len,b),View.state(s))),old,cut,E.next_fuel(len)>:
  match w:
    case Next.Observation{+v,+exact,ready,depth}:
      result(v,D.Buf(old,a),D.Buf(len,b),R.next(R.Reader{D.Buf(old,a),cut,View.state(s)}),
        R.run.state(E.next_fuel(old),(D.Buf(old,a),View.state(s))),R.run.state(E.next_fuel(len),(D.Buf(len,b),View.state(s))),
        old,cut,E.next_fuel(len),exact,Next.native(s,old,a,cut,(D.Buf(old,a),View.state(v)),exact),replay,ready,depth)

def next(+s: View.State,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,+tail: String,+limit: Nat,
    +env: Blob.Extension<old,a,len,b,tail,limit>,+width: N.lt(2n,limit),suffix: D.Suffix<tail>,
    +ready: Step.Ready(View.state(s),old,cut),+depth: Depth.DepthBound(View.state(s),cut),live: Stop.active(View.state(s))) ->
    PollResult<D.Buf(old,a),D.Buf(len,b),R.next(R.Reader{D.Buf(old,a),cut,View.state(s)}),
      R.run.state(E.next_fuel(len),(D.Buf(len,b),View.state(s))),old,cut,E.next_fuel(len)>:
  observed(s,old,a,len,b,cut,Next.next(s,old,a,cut,limit,A.shape(old,a,len,b,tail,limit,env,width),ready,depth),
    Replay.run_view(s,old,a,len,b,cut,tail,limit,env,width,suffix,ready,depth,live))
