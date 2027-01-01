import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./aggregate-finish-proof.bend as Agg
import ./depth-bound-proof.bend as B
import ./frame-depth-proof.bend as Frames
import ./transition-rebase-proof.bend as Step
import ./fuel-adequacy-proof.bend as Adequacy
import ./fuel-credit-proof.bend as Credit
import ./decoder-entry-proof.bend as E
import ./head-invariant-proof.bend as Head
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N

def Enough(-s: R.St,+len: U32) -> Type:
  &t: R.St -> {t == s : R.St} & Adequacy.Enough(E.next_fuel(len),len,t)

def enough_for(+len: U32,+cut: U32,+i: U32,+bias: Nat,-stack: Frames.Frames,depth: Frames.Depth(stack),
    bound: B.Within(cut,i,Agg.size(stack)),phase: N.le(bias,4n),
    -make: Frames.Frames -> R.St,
    finish: @xs: Frames.Frames -> {xs == stack : Frames.Frames} ->
      Credit.Credit(E.next_fuel(len),U32.to_nat(len),U32.to_nat(i),Agg.size(xs),bias) -> Enough(make(stack),len)) ->
    Enough(make(stack),len):
  (+d,(xs,(+eq,+count))) = depth
  +d0 : {Agg.size(stack) == d : Nat} = (%eq : {Agg.size(_) == d : Nat}; count)
  before : B.Within(cut,i,d) = (%d0 : B.Within(cut,i,_); bound)
  h : Credit.Credit(E.next_fuel(len),U32.to_nat(len),U32.to_nat(i),Agg.size(xs),bias) = (
    %Equal.sym(Nat,Agg.size(xs),d,count) : Credit.Credit(E.next_fuel(len),U32.to_nat(len),U32.to_nat(i),_,bias)
    Credit.next_credit(U32.to_nat(len),U32.to_nat(i),d,bias,B.at_most_cursor(cut,i,d,before),phase))
  finish(xs,eq,h)

def positive(+len: U32) -> N.le(1n,E.next_fuel(len)):
  +n = Nat.mul(U32.to_nat(len),2n)
  N.le_trans(1n,4n,E.next_fuel(len),{==},N.le_add_left(4n,n))

def enough(s: R.St,+len: U32,+cut: U32,depth: B.DepthBound(s,cut)) -> Enough(s,len):
  match s:
    case R.SHead{+i,stack}:
      enough_for(len,cut,i,2n,stack,Frames.depth(stack),depth,{==},xs => R.SHead{i,xs},
        xs => eq => h => (R.SHead{i,xs},(Equal.cong(Frames.Frames,R.St,p => R.SHead{i,p},xs,stack,eq),h)))
    case R.SLine{+t,+i,+scan,stack}:
      enough_for(len,cut,i,2n,stack,Frames.depth(stack),depth,{==},xs => R.SLine{t,i,scan,xs},
        xs => eq => h => (R.SLine{t,i,scan,xs},(Equal.cong(Frames.Frames,R.St,p => R.SLine{t,i,scan,p},xs,stack,eq),h)))
    case R.SBlob{+k,+n,+i,stack}:
      enough_for(len,cut,i,2n,stack,Frames.depth(stack),depth,{==},xs => R.SBlob{k,n,i,xs},
        xs => eq => h => (R.SBlob{k,n,i,xs},(Equal.cong(Frames.Frames,R.St,p => R.SBlob{k,n,i,p},xs,stack,eq),h)))
    case R.SDone{v,+i,stack}:
      enough_for(len,cut,i,3n,stack,Frames.depth(stack),depth,{==},xs => R.SDone{v,i,xs},
        xs => eq => h => (R.SDone{v,i,xs},(Equal.cong(Frames.Frames,R.St,p => R.SDone{v,i,p},xs,stack,eq),h)))
    case R.SWait{s1}: (R.SWait{s1},({==},positive(len)))
    case R.SOk{v,i}: (R.SOk{v,i},({==},positive(len)))
    case R.SBad{}: (R.SBad{},({==},positive(len)))
    case R.SMore{}: (R.SMore{},({==},positive(len)))

def from_enough(-s: R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,env: Head.Env<len,a,limit>,
    ready: Step.Ready(s,len,cut),w: Enough(s,len)) -> Adequacy.Finished(E.next_fuel(len),(D.Buf(len,a),s)):
  (t,(+eq,h)) = w
  r : Step.Ready(t,len,cut) = (%Equal.sym(R.St,t,s,eq) : Step.Ready(_,len,cut); ready)
  %eq : Adequacy.Finished(E.next_fuel(len),(D.Buf(len,a),_))
  Adequacy.halt(E.next_fuel(len),t,len,a,cut,limit,env,r,h)

def halted(s: R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,env: Head.Env<len,a,limit>,
    ready: Step.Ready(s,len,cut),depth: B.DepthBound(s,cut)) -> Adequacy.Finished(E.next_fuel(len),(D.Buf(len,a),s)):
  from_enough(s,len,a,cut,limit,env,ready,enough(s,len,cut,depth))
