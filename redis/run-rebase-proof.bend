import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./driver-rebase-proof.bend as Driver
import ./transition-rebase-proof.bend as Step
import ./transition-invariant-proof.bend as Inv
import ./blob-rebase-proof.bend as Compact
import ./blob-prefix-proof.bend as Blob
import ./blob-invariant-proof.bend as BlobInv
import ./head-invariant-proof.bend as InvHead
import ./head-step-rebase-proof.bend as Head
import ./line-step-rebase-proof.bend as Line
import ./item-prefix-proof.bend as Item
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def shape(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+prior: String,+limit: Nat,
    env: Compact.Compacted<old,a,len,b,prior,limit>,width: N.lt(2n,limit)) -> InvHead.Env<old,a,limit>:
  Compact.Compacted{ca,cb,sa,sb,fits,content} = env
  InvHead.Env{Blob.shape(old,a,ca),sa,fits,width}

def RunShift(+f: Nat,-r: Bytes.Bytes & R.St,-s: Bytes.Bytes & R.St,-b: Bytes.Bytes,+cut: U32) -> Type:
  {Driver.buffer_shift(b,R.run.state(f,r),cut) == R.run.state(f,s) : Bytes.Bytes & R.St}

def push(+f: Nat,-before: Bytes.Bytes & R.St,-after: Bytes.Bytes & R.St,-b: Bytes.Bytes,+cut: U32,
    -plain: Bytes.Bytes & R.St,
    left: {before == plain : Bytes.Bytes & R.St},
    right: {Driver.buffer_shift(b,plain,cut) == after : Bytes.Bytes & R.St},
    tail: {Driver.buffer_shift(b,R.run.state(f,plain),cut) == R.run.state(f,Driver.buffer_shift(b,plain,cut)) : Bytes.Bytes & R.St}) ->
    {Driver.buffer_shift(b,R.run.state(f,before),cut) == R.run.state(f,after) : Bytes.Bytes & R.St}:
  %Equal.sym(Bytes.Bytes & R.St,before,plain,left) :
    {Driver.buffer_shift(b,R.run.state(f,_),cut) == R.run.state(f,after) : Bytes.Bytes & R.St}
  %right : {Driver.buffer_shift(b,R.run.state(f,plain),cut) == R.run.state(f,_) : Bytes.Bytes & R.St}
  tail

def shape_right(-b: Bytes.Bytes,+cut: U32,-r: Bytes.Bytes & R.St,-s: Bytes.Bytes & R.St,-q: Bytes.Bytes & R.St,
    shape: {r == q : Bytes.Bytes & R.St},step: {Driver.buffer_shift(b,r,cut) == s : Bytes.Bytes & R.St}) ->
    {Driver.buffer_shift(b,q,cut) == s : Bytes.Bytes & R.St}:
  %shape : {Driver.buffer_shift(b,_,cut) == s : Bytes.Bytes & R.St}
  step

def descend(+f: Nat,-r: Bytes.Bytes & R.St,-s: Bytes.Bytes & R.St,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,
    rebase: {Driver.buffer_shift(D.Buf(len,b),r,cut) == s : Bytes.Bytes & R.St},w: Inv.Follows(r,old,a,cut),
    rest: @next: R.St -> Step.Ready(next,old,cut) ->
      RunShift(f,(D.Buf(old,a),next),(D.Buf(len,b),Driver.shifted(next,cut)),D.Buf(len,b),cut)) -> RunShift(f,r,s,D.Buf(len,b),cut):
  (next,(+eq,ready)) = w
  -q : Bytes.Bytes & R.St = (D.Buf(old,a),next)
  -buf = D.Buf(len,b)
  push(f,r,s,buf,cut,q,eq,shape_right(buf,cut,r,s,q,eq,rebase),rest(next,ready))

def run(fuel: Nat,st: R.St,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,+env: Compact.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},+width: N.lt(2n,limit),ready: Step.Ready(st,old,cut)) ->
    RunShift(fuel,(D.Buf(old,a),st),(D.Buf(len,b),Driver.shifted(st,cut)),D.Buf(len,b),cut):
  match fuel st:
    case 0n _: {==}
    case 1n+_ R.SOk{v,i}: {==}
    case 1n+_ R.SBad{}: {==}
    case 1n+_ R.SMore{}: {==}
    case 1n+_ R.SWait{s}: {==}
    case 1n+ +f R.SHead{+i,stack}:
      Step.Cursor{+lower,upper} = ready
      -left = R.head(i,stack,R.byte(D.Buf(old,a),i))
      +j = U32.sub(i,cut)
      -right = R.head(j,stack,R.byte(D.Buf(len,b),j))
      descend(f,left,right,old,a,len,b,cut,Head.head(i,old,a,len,b,cut,prior,limit,stack,env,prefix,lower,width),
        InvHead.head(i,old,a,cut,limit,stack,shape(old,a,len,b,prior,limit,env,width),Step.Cursor{lower,upper}),
        next => more => run(f,next,old,a,len,b,cut,prior,limit,env,prefix,width,more))
    case 1n+ +f R.SLine{+t,+i,+s,stack}:
      Step.LineReady{+inside,+start,+look,cap,+known} = ready
      -left = R.head.eol(t,i,stack,Bytes.find.from(D.Buf(old,a),"\r\n",s))
      -right = R.head.eol(t,U32.sub(i,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(s,cut)))
      descend(f,left,right,old,a,len,b,cut,Line.line(t,i,s,old,a,len,b,cut,prior,limit,stack,env,prefix,start,width,inside,look,known),
        InvHead.line(t,i,s,old,a,cut,limit,stack,shape(old,a,len,b,prior,limit,env,width),Step.LineReady{inside,start,look,cap,known}),
        next => more => run(f,next,old,a,len,b,cut,prior,limit,env,prefix,width,more))
    case 1n+ +f R.SBlob{+k,+n,+i,stack}:
      Step.BlobReady{+kind,tag,+bound,cursor} = ready
      Step.Cursor{+start,+upper} = cursor
      +ty = Item.blob_tag(kind)
      +j = U32.sub(i,cut)
      %tag : RunShift(1n+f,(D.Buf(old,a),R.SBlob{_,n,i,stack}),(D.Buf(len,b),R.SBlob{_,n,j,stack}),D.Buf(len,b),cut)
      -left = R.blob.room(ty,n,i,stack,Bytes.length(D.Buf(old,a)))
      -right = R.blob.room(ty,n,j,stack,Bytes.length(D.Buf(len,b)))
      descend(f,left,right,old,a,len,b,cut,Compact.step(kind,n,i,old,a,len,b,prior,limit,cut,env,stack,prefix,start,bound),
        BlobInv.blob(kind,i,n,old,a,cut,stack,Step.Cursor{start,upper},bound),next => more => run(f,next,old,a,len,b,cut,prior,limit,env,prefix,width,more))
    case 1n+ +f R.SDone{v,+i,Nil{}}:
      descend(f,(D.Buf(old,a),R.SOk{v,i}),(D.Buf(len,b),R.SOk{v,U32.sub(i,cut)}),old,a,len,b,cut,
        {==},Inv.given(R.SOk{v,i},old,a,cut,ready),next => more => run(f,next,old,a,len,b,cut,prior,limit,env,prefix,width,more))
    case 1n+ +f R.SDone{v,+i,Con{R.Frame{+k,+n,xs},stack}}:
      +last = U32.is_eq(n,1)
      +j = U32.sub(i,cut)
      -items : List<&1,R.Val> = Con{v,xs}
      -left : Bytes.Bytes & R.St = (D.Buf(old,a),R.done.last(last,k,n,items,i,stack))
      -right : Bytes.Bytes & R.St = (D.Buf(len,b),R.done.last(last,k,n,items,j,stack))
      +same = Equal.cong(R.St,Bytes.Bytes & R.St,s => (D.Buf(len,b),s),Driver.shifted(R.done.last(last,k,n,items,i,stack),cut),
        R.done.last(last,k,n,items,j,stack),Driver.done_last(last,k,n,items,i,cut,stack))
      descend(f,left,right,old,a,len,b,cut,same,Inv.done_last(last,k,n,Con{v,xs},i,stack,old,a,cut,ready),
        next => more => run(f,next,old,a,len,b,cut,prior,limit,env,prefix,width,more))
