import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./decoder-entry-proof.bend as E
import ./run-depth-proof.bend as Depth
import ./depth-bound-proof.bend as B
import ./run-invariant-proof.bend as Ready
import ./transition-invariant-proof.bend as Inv
import ./transition-rebase-proof.bend as Step
import ./head-invariant-proof.bend as Head
import ./state-view-proof.bend as View
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

type Observation<-r: Bytes.Bytes & R.St,-len: U32,-a: Tree.Tree<U32>,-cut: U32> is Type:
  Observation{+s: View.State, exact: {r == (D.Buf(len,a),View.state(s)) : Bytes.Bytes & R.St},
    ready: Step.Ready(View.state(s),len,cut),depth: B.DepthBound(View.state(s),cut)}

def observed_at(-r: Bytes.Bytes & R.St,-s: R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+v: View.State,
    +eq: {r == (D.Buf(len,a),s) : Bytes.Bytes & R.St},ready: Step.Ready(s,len,cut),depth: Depth.Bound(r,cut),
    +view: {View.state(v) == s : R.St}) -> Observation<r,len,a,cut>:
  -p : Bytes.Bytes & R.St = (D.Buf(len,a),s)
  -q : Bytes.Bytes & R.St = (D.Buf(len,a),View.state(v))
  +same = Equal.cong(R.St,Bytes.Bytes & R.St,t => (D.Buf(len,a),t),View.state(v),s,view)
  h : Step.Ready(View.state(v),len,cut) = (%Equal.sym(R.St,View.state(v),s,view) : Step.Ready(_,len,cut); ready)
  b : Depth.Bound(q,cut) = (%Equal.sym(Bytes.Bytes & R.St,q,p,same) : Depth.Bound(_,cut); %eq : Depth.Bound(_,cut); depth)
  Observation{v,Equal.trans(Bytes.Bytes & R.St,r,p,q,eq,Equal.sym(Bytes.Bytes & R.St,q,p,same)),h,b}

def observed(-r: Bytes.Bytes & R.St,-s: R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,
    eq: {r == (D.Buf(len,a),s) : Bytes.Bytes & R.St},ready: Step.Ready(s,len,cut),depth: Depth.Bound(r,cut),reify: View.View(s)) -> Observation<r,len,a,cut>:
  (+v,view) = reify
  observed_at(r,s,len,a,cut,v,eq,ready,depth,view)

def observe(-r: Bytes.Bytes & R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,ready: Inv.Follows(r,len,a,cut),depth: Depth.Bound(r,cut)) ->
    Observation<r,len,a,cut>:
  (s,(eq,h)) = ready
  observed(r,s,len,a,cut,eq,h,depth,View.view(s))

def next(+v: View.State,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,+env: Head.Env<len,a,limit>,+ready: Step.Ready(View.state(v),len,cut),
    depth: B.DepthBound(View.state(v),cut)) -> Observation<R.run.state(E.next_fuel(len),(D.Buf(len,a),View.state(v))),len,a,cut>:
  +f = E.next_fuel(len)
  observe(R.run.state(f,(D.Buf(len,a),View.state(v))),len,a,cut,
    Ready.run(f,View.state(v),len,a,cut,limit,env,ready),Depth.run(f,View.state(v),len,a,cut,limit,env,ready,depth))

def native(+v: View.State,+len: U32,+a: Tree.Tree<U32>,+cut: U32,-r: Bytes.Bytes & R.St,
    eq: {R.run.state(E.next_fuel(len),(D.Buf(len,a),View.state(v))) == r : Bytes.Bytes & R.St}) ->
    {R.next(R.Reader{D.Buf(len,a),cut,View.state(v)}) == R.next.of(cut,r) : R.Reader & R.Next}:
  Equal.cong(Bytes.Bytes & R.St,R.Reader & R.Next,p => R.next.of(cut,p),R.run.state(E.next_fuel(len),(D.Buf(len,a),View.state(v))),r,eq)
