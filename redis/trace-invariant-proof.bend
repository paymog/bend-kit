import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./decoder-entry-proof.bend as Entry
import ./transition-rebase-proof.bend as Step
import ./depth-bound-proof.bend as Depth
import ./state-view-proof.bend as View
import ./feed-entry-proof.bend as Feed
import ./trace-buffer-proof.bend as B
import ./nonpark-proof.bend as Stop
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def Reader(+s: View.State,+n: U32,+t: Tree.Tree<U32>,+cut: U32) -> R.Reader:
  R.Reader{D.Buf(n,t),cut,View.state(s)}

def Run(+s: View.State,+n: U32,+t: Tree.Tree<U32>) -> Bytes.Bytes & R.St:
  R.run.state(Entry.next_fuel(n),(D.Buf(n,t),View.state(s)))

def Same(+s: View.State,+q: View.State,+n: U32,+t: Tree.Tree<U32>) -> Data:
  {Run(s,n,t) == Run(q,n,t) : Bytes.Bytes & R.St}

type Phase<-s: View.State,-n: U32,-pos: U32> is Data:
  Phase{ready: Step.Ready(View.state(s),n,pos),depth: Depth.DepthBound(View.state(s),pos),live: Feed.FeedPhase(s)}

def live(+s: View.State,h: Feed.FeedPhase(s)) -> Stop.active(View.state(s)):
  match s:
    case View.Head{i,stack}: Unit{}
    case View.Line{t,i,scan,stack}: Unit{}
    case View.Blob{k,n,i,stack}: Unit{}
    case View.BadState{}: Unit{}
    case View.Ok{v,i}: Unit{}
    case View.DoneState{v,i,stack}: Unit{}
    case View.MoreState{}: Unit{}
    case View.WaitState{s1}: h

def head(+pos: U32,+n: U32,inside: N.le(U32.to_nat(pos),U32.to_nat(n))) -> Phase<View.Head{pos,Nil{}},n,pos>:
  Phase{Step.Cursor{N.le_refl(U32.to_nat(pos)),inside},Depth.start(pos,pos,N.le_refl(U32.to_nat(pos))),Unit{}}

def bad(+n: U32,+pos: U32) -> Phase<View.BadState{},n,pos>:
  Phase{Unit{},Unit{},Unit{}}

type Aligned<-a: R.Reader,-b: R.Reader,-tail: String,-limit: Nat> is Type:
  Aligned{+old: U32,+seen: Tree.Tree<U32>,+len: U32,+whole: Tree.Tree<U32>,+pos: U32,+s: View.State,+q: View.State,
    actual: {a == Reader(s,old,seen,pos) : R.Reader},oracle: {b == Reader(q,len,whole,pos) : R.Reader},
    va: B.Valid<old,seen,limit>,vb: B.Valid<len,whole,limit>,inside: N.le(U32.to_nat(pos),U32.to_nat(old)),
    state_a: Phase<s,old,pos>,state_b: Phase<q,len,pos>,joined: {B.Text(len,whole) == B.Text(old,seen) ++ tail : String},
    agreement: Same(s,q,len,whole)}

def aligned(+old: U32,+seen: Tree.Tree<U32>,+len: U32,+whole: Tree.Tree<U32>,+pos: U32,+s: View.State,+q: View.State,+tail: String,+limit: Nat,
    va: B.Valid<old,seen,limit>,vb: B.Valid<len,whole,limit>,inside: N.le(U32.to_nat(pos),U32.to_nat(old)),
    pa: Phase<s,old,pos>,pb: Phase<q,len,pos>,joined: {B.Text(len,whole) == B.Text(old,seen) ++ tail : String},
    agreement: Same(s,q,len,whole)) -> Aligned<Reader(s,old,seen,pos),Reader(q,len,whole,pos),tail,limit>:
  Aligned{old,seen,len,whole,pos,s,q,{==},{==},va,vb,inside,pa,pb,joined,agreement}