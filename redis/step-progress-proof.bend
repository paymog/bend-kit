import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./aggregate-finish-proof.bend as Agg
import ./transition-rebase-proof.bend as Step
import ./transition-invariant-proof.bend as Inv
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

# A byte-reading transition can continue only by pushing an aggregate frame
# or by finishing an item. Parked, rejected, and terminal states do not recurse.
def Progress(s: R.St,-stack: List<&1,R.Frame>,+min: Nat) -> Type:
  match s:
    case R.SHead{+i,frames}: N.le(min,U32.to_nat(i)) & {Agg.size(frames) == 1n+Agg.size(stack) : Nat}
    case R.SDone{v,+i,frames}: N.le(min,U32.to_nat(i)) & {Agg.size(frames) == Agg.size(stack) : Nat}
    case R.SLine{t,i,scan,frames}: Empty
    case R.SBlob{k,n,i,frames}: Empty
    case _: Unit

def Edge(-r: Bytes.Bytes & R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,-stack: List<&1,R.Frame>,+min: Nat) -> Type:
  &s: R.St -> {r == (D.Buf(len,a),s) : Bytes.Bytes & R.St} & Step.Ready(s,len,cut) & Progress(s,stack,min)

def given(s: R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,-stack: List<&1,R.Frame>,+min: Nat,
    ready: Step.Ready(s,len,cut),progress: Progress(s,stack,min)) -> Edge((D.Buf(len,a),s),len,a,cut,stack,min):
  (s,({==},ready,progress))

def forget(-r: Bytes.Bytes & R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,-stack: List<&1,R.Frame>,+min: Nat,
    edge: Edge(r,len,a,cut,stack,min)) -> Inv.Follows(r,len,a,cut):
  (s,(eq,ready,progress)) = edge
  (s,(eq,ready))

def lower_state(s: R.St,-r: Bytes.Bytes & R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,-stack: List<&1,R.Frame>,+min: Nat,+low: Nat,
    eq: {r == (D.Buf(len,a),s) : Bytes.Bytes & R.St},ready: Step.Ready(s,len,cut),progress: Progress(s,stack,min),before: N.le(low,min)) ->
    Edge(r,len,a,cut,stack,low):
  match s:
    case R.SHead{+i,frames}:
      (at,depth) = progress
      (R.SHead{i,frames},(eq,ready,(N.le_trans(low,min,U32.to_nat(i),before,at),depth)))
    case R.SDone{v,+i,frames}:
      (at,depth) = progress
      (R.SDone{v,i,frames},(eq,ready,(N.le_trans(low,min,U32.to_nat(i),before,at),depth)))
    case R.SLine{t,i,scan,frames}: (R.SLine{t,i,scan,frames},(eq,ready,progress))
    case R.SBlob{k,n,i,frames}: (R.SBlob{k,n,i,frames},(eq,ready,progress))
    case R.SWait{s1}: (R.SWait{s1},(eq,ready,progress))
    case R.SMore{}: (R.SMore{},(eq,ready,progress))
    case R.SBad{}: (R.SBad{},(eq,ready,progress))
    case R.SOk{v,i}: (R.SOk{v,i},(eq,ready,progress))

def lower(-r: Bytes.Bytes & R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,-stack: List<&1,R.Frame>,+min: Nat,+low: Nat,
    edge: Edge(r,len,a,cut,stack,min),before: N.le(low,min)) -> Edge(r,len,a,cut,stack,low):
  (s,(eq,ready,progress)) = edge
  lower_state(s,r,len,a,cut,stack,min,low,eq,ready,progress,before)
