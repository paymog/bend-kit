import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./aggregate-finish-proof.bend as Agg
import ./frame-depth-proof.bend as Frames
import ./fuel-credit-proof.bend as C
import ./run-fuel-proof.bend as Fuel
import ./step-progress-proof.bend as P
import ./transition-rebase-proof.bend as Step
import ./head-invariant-proof.bend as Head
import ./blob-invariant-proof.bend as Blob
import ./item-prefix-proof.bend as Item
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def Enough(+f: Nat,+len: U32,s: R.St) -> Type:
  match s:
    case R.SHead{i,stack}: C.Credit(f,U32.to_nat(len),U32.to_nat(i),Agg.size(stack),2n)
    case R.SLine{t,i,scan,stack}: C.Credit(f,U32.to_nat(len),U32.to_nat(i),Agg.size(stack),2n)
    case R.SBlob{k,n,i,stack}: C.Credit(f,U32.to_nat(len),U32.to_nat(i),Agg.size(stack),2n)
    case R.SDone{v,i,stack}: C.Credit(f,U32.to_nat(len),U32.to_nat(i),Agg.size(stack),3n)
    case _: N.le(1n,f)

def Finished(+f: Nat,-p: Bytes.Bytes & R.St) -> Type:
  {Fuel.halted(f,p) == True{} : Bool}

def zero(s: R.St,+len: U32,+cut: U32,ready: Step.Ready(s,len,cut),credit: Enough(0n,len,s)) -> Empty:
  match s:
    case R.SHead{+i,stack}:
      Step.Cursor{lower,upper} = ready
      C.zero(U32.to_nat(len),U32.to_nat(i),Agg.size(stack),2n,upper,{==},credit)
    case R.SLine{t,+i,scan,stack}:
      Step.LineReady{inside,start,look,cap,known} = ready
      C.zero(U32.to_nat(len),U32.to_nat(i),Agg.size(stack),2n,N.le_of_lt(U32.to_nat(i),U32.to_nat(len),inside),{==},credit)
    case R.SBlob{k,n,+i,stack}:
      Step.BlobReady{kind,tag,bound,cursor} = ready
      Step.Cursor{lower,upper} = cursor
      C.zero(U32.to_nat(len),U32.to_nat(i),Agg.size(stack),2n,upper,{==},credit)
    case R.SDone{v,+i,stack}:
      Step.Cursor{lower,upper} = ready
      C.zero(U32.to_nat(len),U32.to_nat(i),Agg.size(stack),3n,upper,{==},credit)
    case R.SOk{v,i}: N.lt_zero(0n,N.lt_of_succ_le(0n,0n,credit))
    case R.SWait{s1}: N.lt_zero(0n,N.lt_of_succ_le(0n,0n,credit))
    case R.SBad{}: N.lt_zero(0n,N.lt_of_succ_le(0n,0n,credit))
    case R.SMore{}: N.lt_zero(0n,N.lt_of_succ_le(0n,0n,credit))

def translate(+f: Nat,+len: U32,+i: U32,+j: U32,+d: Nat,+e: Nat,+bias: Nat,-stack: Frames.Frames,
    at: {Agg.size(stack) == e : Nat},near: N.le(Nat.add(U32.to_nat(i),2n),U32.to_nat(j)),
    frames: N.le(e,1n+d),phase: N.le(bias,3n),credit: C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),d,2n)) ->
    C.Credit(f,U32.to_nat(len),U32.to_nat(j),Agg.size(stack),bias):
  %Equal.sym(Nat,Agg.size(stack),e,at) : C.Credit(f,U32.to_nat(len),U32.to_nat(j),_,bias)
  C.advance(f,U32.to_nat(len),U32.to_nat(i),U32.to_nat(j),d,e,bias,near,frames,phase,credit)

def move(s: R.St,+f: Nat,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+i: U32,+d: Nat,-prev: Frames.Frames,
    +depth: {Agg.size(prev) == d : Nat},+room: N.le(U32.to_nat(i),U32.to_nat(len)),
    credit: C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),d,2n),
    ready: Step.Ready(s,len,cut),progress: P.Progress(s,prev,Nat.add(U32.to_nat(i),2n)),
    rest: @s1: R.St -> Step.Ready(s1,len,cut) -> Enough(f,len,s1) -> Finished(f,(D.Buf(len,a),s1))) -> Finished(f,(D.Buf(len,a),s)):
  match s:
    case R.SHead{+j,stack}:
      (near,n) = progress
      +e = Equal.trans(Nat,Agg.size(stack),1n+Agg.size(prev),1n+d,n,Equal.cong(Nat,Nat,k => 1n+k,Agg.size(prev),d,depth))
      rest(R.SHead{j,stack},ready,translate(f,len,i,j,d,1n+d,2n,stack,e,near,N.le_refl(1n+d),{==},credit))
    case R.SDone{v,+j,stack}:
      (near,n) = progress
      +e = Equal.trans(Nat,Agg.size(stack),Agg.size(prev),d,n,depth)
      rest(R.SDone{v,j,stack},ready,translate(f,len,i,j,d,d,3n,stack,e,near,N.le_add_left(d,1n),{==},credit))
    case R.SBlob{k,n,j,stack}: Empty.absurd(Finished(f,(D.Buf(len,a),R.SBlob{k,n,j,stack})),progress)
    case R.SLine{t,j,p,stack}: Empty.absurd(Finished(f,(D.Buf(len,a),R.SLine{t,j,p,stack})),progress)
    case R.SWait{s1}: rest(R.SWait{s1},ready,C.one_left(f,U32.to_nat(len),U32.to_nat(i),d,2n,room,{==},credit))
    case R.SBad{}: rest(R.SBad{},ready,C.one_left(f,U32.to_nat(len),U32.to_nat(i),d,2n,room,{==},credit))
    case R.SMore{}: rest(R.SMore{},ready,C.one_left(f,U32.to_nat(len),U32.to_nat(i),d,2n,room,{==},credit))
    case R.SOk{v,j}: rest(R.SOk{v,j},ready,C.one_left(f,U32.to_nat(len),U32.to_nat(i),d,2n,room,{==},credit))

def moved(+f: Nat,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+i: U32,+d: Nat,-prev: Frames.Frames,-r: Bytes.Bytes & R.St,
    depth: {Agg.size(prev) == d : Nat},room: N.le(U32.to_nat(i),U32.to_nat(len)),credit: C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),d,2n),
    w: P.Edge(r,len,a,cut,prev,Nat.add(U32.to_nat(i),2n)),
    rest: @s: R.St -> Step.Ready(s,len,cut) -> Enough(f,len,s) -> Finished(f,(D.Buf(len,a),s))) -> Finished(f,r):
  (s,(eq,ready,progress)) = w
  %Equal.sym(Bytes.Bytes & R.St,r,(D.Buf(len,a),s),eq) : Finished(f,_)
  move(s,f,len,a,cut,i,d,prev,depth,room,credit,ready,progress,rest)

def read(+f: Nat,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+i: U32,-prev: Frames.Frames,-next: Frames.Frames -> Bytes.Bytes & R.St,
    w: Frames.Depth(prev),room: N.le(U32.to_nat(i),U32.to_nat(len)),credit: C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),Agg.size(prev),2n),
    step: @xs: Frames.Frames -> P.Edge(next(xs),len,a,cut,xs,Nat.add(U32.to_nat(i),2n)),
    rest: @s: R.St -> Step.Ready(s,len,cut) -> Enough(f,len,s) -> Finished(f,(D.Buf(len,a),s))) -> Finished(f,next(prev)):
  (+d,(xs,(+eq,+depth))) = w
  +before : {Agg.size(prev) == d : Nat} = (%eq : {Agg.size(_) == d : Nat}; depth)
  h : C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),d,2n) =
    (%before : C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),_,2n); credit)
  %eq : Finished(f,next(_))
  moved(f,len,a,cut,i,d,xs,next(xs),depth,room,h,step(xs),rest)

def done_frame(last: Bool,+f: Nat,+k: U32,+left: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,
    xs: List<&1,R.Val>,stack: Frames.Frames,+d: Nat,+depth: {Agg.size(stack) == d : Nat},ready: Step.Cursor<i,len,cut>,
    credit: C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),1n+d,3n),
    rest: @s: R.St -> Step.Ready(s,len,cut) -> Enough(f,len,s) -> Finished(f,(D.Buf(len,a),s))) ->
    Finished(f,(D.Buf(len,a),R.done.last(last,k,left,xs,i,stack))):
  match last:
    case True{}:
      h : C.Credit(f,U32.to_nat(len),U32.to_nat(i),Agg.size(stack),3n) = (
        %Equal.sym(Nat,Agg.size(stack),d,depth) : C.Credit(f,U32.to_nat(len),U32.to_nat(i),_,3n)
        C.settle(f,U32.to_nat(len),U32.to_nat(i),1n+d,d,3n,C.pop(U32.to_nat(len),d),credit))
      rest(R.SDone{R.kind.val(k,List.reverse(&1,R.Val,xs)),i,stack},ready,h)
    case False{}:
      h : C.Credit(f,U32.to_nat(len),U32.to_nat(i),1n+Agg.size(stack),2n) = (
        %Equal.sym(Nat,Agg.size(stack),d,depth) : C.Credit(f,U32.to_nat(len),U32.to_nat(i),1n+_,2n)
        C.settle(f,U32.to_nat(len),U32.to_nat(i),1n+d,1n+d,2n,C.sibling(U32.to_nat(len),1n+d),credit))
      rest(R.SHead{i,Con{R.Frame{k,U32.sub(left,1),xs},stack}},ready,h)

def unwind(+f: Nat,+k: U32,+left: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,xs: List<&1,R.Val>,-stack: Frames.Frames,
    w: Frames.Depth(stack),ready: Step.Cursor<i,len,cut>,credit: C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),1n+Agg.size(stack),3n),
    rest: @s: R.St -> Step.Ready(s,len,cut) -> Enough(f,len,s) -> Finished(f,(D.Buf(len,a),s))) ->
    Finished(f,(D.Buf(len,a),R.done.last(U32.is_eq(left,1),k,left,xs,i,stack))):
  (+d,(tail,(+eq,+depth))) = w
  +before : {Agg.size(stack) == d : Nat} = (%eq : {Agg.size(_) == d : Nat}; depth)
  h : C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),1n+d,3n) =
    (%before : C.Credit(1n+f,U32.to_nat(len),U32.to_nat(i),1n+_,3n); credit)
  %eq : Finished(f,(D.Buf(len,a),R.done.last(U32.is_eq(left,1),k,left,xs,i,_)))
  done_frame(U32.is_eq(left,1),f,k,left,i,len,a,cut,xs,tail,d,depth,ready,h,rest)

def halt(f: Nat,s: R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,+env: Head.Env<len,a,limit>,
    ready: Step.Ready(s,len,cut),credit: Enough(f,len,s)) -> Finished(f,(D.Buf(len,a),s)):
  match f s:
    case 0n st: Empty.absurd(Finished(0n,(D.Buf(len,a),st)),zero(st,len,cut,ready,credit))
    case 1n+_ R.SOk{v,i}: {==}
    case 1n+_ R.SWait{s1}: {==}
    case 1n+_ R.SBad{}: {==}
    case 1n+_ R.SMore{}: {==}
    case 1n+ +g R.SHead{+i,stack}:
      Step.Cursor{lower,+upper} = ready
      read(g,len,a,cut,i,stack,(xs => R.head(i,xs,R.byte(D.Buf(len,a),i))),Frames.depth(stack),upper,credit,
        xs => Head.head_edge(i,len,a,cut,limit,xs,env,Step.Cursor{lower,upper}),
        s1 => h => enough => halt(g,s1,len,a,cut,limit,env,h,enough))
    case 1n+ +g R.SLine{+t,+i,+scan,stack}:
      Step.LineReady{+inside,start,look,cap,known} = ready
      read(g,len,a,cut,i,stack,(xs => R.head.eol(t,i,xs,Bytes.find.from(D.Buf(len,a),"\r\n",scan))),Frames.depth(stack),
        N.le_of_lt(U32.to_nat(i),U32.to_nat(len),inside),credit,
        xs => Head.line_edge(t,i,scan,len,a,cut,limit,xs,env,Step.LineReady{inside,start,look,cap,known}),
        s1 => h => enough => halt(g,s1,len,a,cut,limit,env,h,enough))
    case 1n+ +g R.SBlob{+k,+n,+i,stack}:
      Step.BlobReady{+kind,tag,bound,cursor} = ready
      Step.Cursor{lower,+upper} = cursor
      %tag : Finished(1n+g,(D.Buf(len,a),R.SBlob{_,n,i,stack}))
      read(g,len,a,cut,i,stack,(xs => R.blob.room(Item.blob_tag(kind),n,i,xs,Bytes.length(D.Buf(len,a)))),Frames.depth(stack),upper,credit,
        xs => Blob.blob_edge(kind,i,n,len,a,cut,xs,Step.Cursor{lower,upper},bound),
        s1 => h => enough => halt(g,s1,len,a,cut,limit,env,h,enough))
    case 1n+ +g R.SDone{v,+i,Nil{}}:
      Step.Cursor{lower,+upper} = ready
      halt(g,R.SOk{v,i},len,a,cut,limit,env,Step.Cursor{lower,upper},C.one_left(g,U32.to_nat(len),U32.to_nat(i),0n,3n,upper,{==},credit))
    case 1n+ +g R.SDone{v,+i,Con{R.Frame{+k,+left,xs},stack}}:
      unwind(g,k,left,i,len,a,cut,Con{v,xs},stack,Frames.depth(stack),ready,credit,
        s1 => h => enough => halt(g,s1,len,a,cut,limit,env,h,enough))
