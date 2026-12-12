import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./aggregate-finish-proof.bend as Agg
import ./frame-depth-proof.bend as Frames
import ./step-progress-proof.bend as P
import ./depth-bound-proof.bend as B
import ./transition-rebase-proof.bend as Step
import ./head-invariant-proof.bend as Head
import ./blob-invariant-proof.bend as Blob
import ./item-prefix-proof.bend as Item
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def Bound(r: Bytes.Bytes & R.St,+cut: U32) -> Type:
  (b,s) = r
  B.DepthBound(s,cut)

def adjusted(+cut: U32,+i: U32,+j: U32,+d: Nat,-stack: Frames.Frames,
    at: {Agg.size(stack) == d : Nat},before: B.Within(cut,i,d),forward: N.le(U32.to_nat(i),U32.to_nat(j))) ->
    B.Within(cut,j,Agg.size(stack)):
  %Equal.sym(Nat,Agg.size(stack),d,at) : B.Within(cut,j,_)
  B.cursor(cut,i,j,d,before,forward)

def waiting(s: R.St,+cut: U32,+i: U32,+d: Nat,-prev: Frames.Frames,depth: {Agg.size(prev) == d : Nat},
    before: B.Within(cut,i,d),proof: P.Waiting(s,prev,U32.to_nat(i))) -> B.DepthBound(s,cut):
  match s:
    case R.SHead{+j,xs}:
      (forward,at) = proof
      adjusted(cut,i,j,d,xs,Equal.trans(Nat,Agg.size(xs),Agg.size(prev),d,at,depth),before,forward)
    case R.SLine{t,+j,scan,xs}:
      (forward,at) = proof
      adjusted(cut,i,j,d,xs,Equal.trans(Nat,Agg.size(xs),Agg.size(prev),d,at,depth),before,forward)
    case R.SBlob{k,n,+j,xs}:
      (forward,at) = proof
      adjusted(cut,i,j,d,xs,Equal.trans(Nat,Agg.size(xs),Agg.size(prev),d,at,depth),before,forward)
    case R.SDone{v,j,xs}: Empty.absurd(B.DepthBound(R.SDone{v,j,xs},cut),proof)
    case R.SWait{s1}: Empty.absurd(B.DepthBound(s1,cut),proof)
    case R.SOk{v,j}: Unit{}
    case R.SBad{}: Unit{}
    case R.SMore{}: Unit{}

def wait_run(f: Nat,s: R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+i: U32,+d: Nat,-prev: Frames.Frames,
    depth: {Agg.size(prev) == d : Nat},before: B.Within(cut,i,d),proof: P.Waiting(s,prev,U32.to_nat(i))) ->
    Bound(R.run.state(f,(D.Buf(len,a),R.SWait{s})),cut):
  match f:
    case 0n: Unit{}
    case 1n+g: waiting(s,cut,i,d,prev,depth,before,proof)

def move(s: R.St,+f: Nat,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+i: U32,+d: Nat,-prev: Frames.Frames,
    depth: {Agg.size(prev) == d : Nat},before: B.Within(cut,i,d),ready: Step.Ready(s,len,cut),progress: P.Progress(s,prev,Nat.add(U32.to_nat(i),2n)),
    rest: @s1: R.St -> Step.Ready(s1,len,cut) -> B.DepthBound(s1,cut) -> Bound(R.run.state(f,(D.Buf(len,a),s1)),cut)) ->
    Bound(R.run.state(f,(D.Buf(len,a),s)),cut):
  match s:
    case R.SHead{+j,stack}:
      (near,at) = progress
      +e = Equal.trans(Nat,Agg.size(stack),1n+Agg.size(prev),1n+d,at,Equal.cong(Nat,Nat,k => 1n+k,Agg.size(prev),d,depth))
      h : B.Within(cut,j,Agg.size(stack)) = (%Equal.sym(Nat,Agg.size(stack),1n+d,e) : B.Within(cut,j,_); B.pushed(cut,i,j,d,before,near))
      rest(R.SHead{j,stack},ready,h)
    case R.SDone{v,+j,stack}:
      (near,at) = progress
      +x = U32.to_nat(i)
      +y = U32.to_nat(j)
      +e = Equal.trans(Nat,Agg.size(stack),Agg.size(prev),d,at,depth)
      rest(R.SDone{v,j,stack},ready,adjusted(cut,i,j,d,stack,e,before,N.le_trans(x,Nat.add(x,2n),y,N.le_add_right(x,2n),near)))
    case R.SWait{s1}:
      +floor = U32.to_nat(i)
      +same : N.le(floor,Nat.sub(Nat.add(floor,2n),2n)) = (
        %Equal.sym(Nat,Nat.sub(Nat.add(floor,2n),2n),floor,N.add_sub_cancel(floor,2n)) : N.le(floor,_)
        N.le_refl(floor))
      wait_run(f,s1,len,a,cut,i,d,prev,depth,before,progress(floor,same))
    case R.SBlob{k,n,j,stack}: Empty.absurd(Bound(R.run.state(f,(D.Buf(len,a),R.SBlob{k,n,j,stack})),cut),progress)
    case R.SLine{t,j,p,stack}: Empty.absurd(Bound(R.run.state(f,(D.Buf(len,a),R.SLine{t,j,p,stack})),cut),progress)
    case R.SBad{}: rest(R.SBad{},ready,Unit{})
    case R.SMore{}: rest(R.SMore{},ready,Unit{})
    case R.SOk{v,j}: rest(R.SOk{v,j},ready,Unit{})

def moved(+f: Nat,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+i: U32,+d: Nat,-prev: Frames.Frames,-r: Bytes.Bytes & R.St,
    depth: {Agg.size(prev) == d : Nat},before: B.Within(cut,i,d),w: P.Edge(r,len,a,cut,prev,Nat.add(U32.to_nat(i),2n)),
    rest: @s: R.St -> Step.Ready(s,len,cut) -> B.DepthBound(s,cut) -> Bound(R.run.state(f,(D.Buf(len,a),s)),cut)) -> Bound(R.run.state(f,r),cut):
  (s,(eq,ready,progress)) = w
  %Equal.sym(Bytes.Bytes & R.St,r,(D.Buf(len,a),s),eq) : Bound(R.run.state(f,_),cut)
  move(s,f,len,a,cut,i,d,prev,depth,before,ready,progress,rest)

def read(+f: Nat,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+i: U32,-prev: Frames.Frames,-next: Frames.Frames -> Bytes.Bytes & R.St,
    w: Frames.Depth(prev),before: B.Within(cut,i,Agg.size(prev)),
    step: @xs: Frames.Frames -> P.Edge(next(xs),len,a,cut,xs,Nat.add(U32.to_nat(i),2n)),
    rest: @s: R.St -> Step.Ready(s,len,cut) -> B.DepthBound(s,cut) -> Bound(R.run.state(f,(D.Buf(len,a),s)),cut)) -> Bound(R.run.state(f,next(prev)),cut):
  (+d,(xs,(+eq,+depth))) = w
  +count : {Agg.size(prev) == d : Nat} = (%eq : {Agg.size(_) == d : Nat}; depth)
  h : B.Within(cut,i,d) = (%count : B.Within(cut,i,_); before)
  %eq : Bound(R.run.state(f,next(_)),cut)
  moved(f,len,a,cut,i,d,xs,next(xs),depth,h,step(xs),rest)

def done_last(last: Bool,+f: Nat,+kind: U32,+left: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,
    xs: List<&1,R.Val>,stack: Frames.Frames,+d: Nat,depth: {Agg.size(stack) == d : Nat},
    ready: Step.Cursor<i,len,cut>,before: B.Within(cut,i,1n+d),
    rest: @s: R.St -> Step.Ready(s,len,cut) -> B.DepthBound(s,cut) -> Bound(R.run.state(f,(D.Buf(len,a),s)),cut)) ->
    Bound(R.run.state(f,(D.Buf(len,a),R.done.last(last,kind,left,xs,i,stack))),cut):
  match last:
    case True{}:
      h : B.Within(cut,i,Agg.size(stack)) = (%Equal.sym(Nat,Agg.size(stack),d,depth) : B.Within(cut,i,_); B.popped(cut,i,d,before))
      rest(R.SDone{R.kind.val(kind,List.reverse(&1,R.Val,xs)),i,stack},ready,h)
    case False{}:
      h : B.Within(cut,i,1n+Agg.size(stack)) = (%Equal.sym(Nat,Agg.size(stack),d,depth) : B.Within(cut,i,1n+_); before)
      rest(R.SHead{i,Con{R.Frame{kind,U32.sub(left,1),xs},stack}},ready,h)

def unwind(+f: Nat,+k: U32,+left: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,xs: List<&1,R.Val>,-stack: Frames.Frames,
    w: Frames.Depth(stack),ready: Step.Cursor<i,len,cut>,before: B.Within(cut,i,1n+Agg.size(stack)),
    rest: @s: R.St -> Step.Ready(s,len,cut) -> B.DepthBound(s,cut) -> Bound(R.run.state(f,(D.Buf(len,a),s)),cut)) ->
    Bound(R.run.state(f,(D.Buf(len,a),R.done.last(U32.is_eq(left,1),k,left,xs,i,stack))),cut):
  (+d,(tail,(+eq,+depth))) = w
  +count : {Agg.size(stack) == d : Nat} = (%eq : {Agg.size(_) == d : Nat}; depth)
  h : B.Within(cut,i,1n+d) = (%count : B.Within(cut,i,1n+_); before)
  %eq : Bound(R.run.state(f,(D.Buf(len,a),R.done.last(U32.is_eq(left,1),k,left,xs,i,_))),cut)
  done_last(U32.is_eq(left,1),f,k,left,i,len,a,cut,xs,tail,d,depth,ready,h,rest)

def run(f: Nat,s: R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,+env: Head.Env<len,a,limit>,
    ready: Step.Ready(s,len,cut),initial: B.DepthBound(s,cut)) -> Bound(R.run.state(f,(D.Buf(len,a),s)),cut):
  match f s:
    case 0n _: Unit{}
    case 1n+_ R.SOk{v,i}: Unit{}
    case 1n+_ R.SWait{s1}: initial
    case 1n+_ R.SBad{}: Unit{}
    case 1n+_ R.SMore{}: Unit{}
    case 1n+ +g R.SHead{+i,stack}:
      read(g,len,a,cut,i,stack,(xs => R.head(i,xs,R.byte(D.Buf(len,a),i))),Frames.depth(stack),initial,
        xs => Head.head_edge(i,len,a,cut,limit,xs,env,ready),s1 => h => before => run(g,s1,len,a,cut,limit,env,h,before))
    case 1n+ +g R.SLine{+t,+i,+scan,stack}:
      read(g,len,a,cut,i,stack,(xs => R.head.eol(t,i,xs,Bytes.find.from(D.Buf(len,a),"\r\n",scan))),Frames.depth(stack),initial,
        xs => Head.line_edge(t,i,scan,len,a,cut,limit,xs,env,ready),s1 => h => before => run(g,s1,len,a,cut,limit,env,h,before))
    case 1n+ +g R.SBlob{+k,+n,+i,stack}:
      Step.BlobReady{+kind,tag,bound,cursor} = ready
      %tag : Bound(R.run.state(1n+g,(D.Buf(len,a),R.SBlob{_,n,i,stack})),cut)
      read(g,len,a,cut,i,stack,(xs => R.blob.room(Item.blob_tag(kind),n,i,xs,Bytes.length(D.Buf(len,a)))),Frames.depth(stack),initial,
        xs => Blob.blob_edge(kind,i,n,len,a,cut,xs,cursor,bound),s1 => h => before => run(g,s1,len,a,cut,limit,env,h,before))
    case 1n+ +g R.SDone{v,+i,Nil{}}:
      run(g,R.SOk{v,i},len,a,cut,limit,env,ready,Unit{})
    case 1n+ +g R.SDone{v,+i,Con{R.Frame{+k,+left,xs},stack}}:
      unwind(g,k,left,i,len,a,cut,Con{v,xs},stack,Frames.depth(stack),ready,initial,
        s1 => h => before => run(g,s1,len,a,cut,limit,env,h,before))
