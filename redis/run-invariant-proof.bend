import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./transition-rebase-proof.bend as Step
import ./transition-invariant-proof.bend as Inv
import ./head-invariant-proof.bend as Head
import ./blob-invariant-proof.bend as Blob
import ./item-prefix-proof.bend as Item
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def descend(+f: Nat,-r: Bytes.Bytes & R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,w: Inv.Follows(r,len,a,cut),
    rest: @s: R.St -> Step.Ready(s,len,cut) -> Inv.Follows(R.run.state(f,(D.Buf(len,a),s)),len,a,cut)) ->
    Inv.Follows(R.run.state(f,r),len,a,cut):
  (s,(eq,h)) = w
  %Equal.sym(Bytes.Bytes & R.St,r,(D.Buf(len,a),s),eq) : Inv.Follows(R.run.state(f,_),len,a,cut)
  rest(s,h)

def run(f: Nat,st: R.St,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,+env: Head.Env<len,a,limit>,ready: Step.Ready(st,len,cut)) ->
    Inv.Follows(R.run.state(f,(D.Buf(len,a),st)),len,a,cut):
  match f st:
    case 0n _: Inv.given(R.SBad{},len,a,cut,Unit{})
    case 1n+_ R.SOk{v,i}: Inv.given(R.SOk{v,i},len,a,cut,ready)
    case 1n+_ R.SWait{s}: Inv.given(s,len,a,cut,ready)
    case 1n+_ R.SBad{}: Inv.given(R.SBad{},len,a,cut,Unit{})
    case 1n+_ R.SMore{}: Inv.given(R.SMore{},len,a,cut,Unit{})
    case 1n+ +g R.SHead{+i,stack}:
      descend(g,R.head(i,stack,R.byte(D.Buf(len,a),i)),len,a,cut,Head.head(i,len,a,cut,limit,stack,env,ready),
        s => h => run(g,s,len,a,cut,limit,env,h))
    case 1n+ +g R.SLine{+t,+i,+scan,stack}:
      descend(g,R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,a),"\r\n",scan)),len,a,cut,
        Head.line(t,i,scan,len,a,cut,limit,stack,env,ready),s => h => run(g,s,len,a,cut,limit,env,h))
    case 1n+ +g R.SBlob{+k,+n,+i,stack}:
      Step.BlobReady{+kind,tag,bound,cursor} = ready
      %tag : Inv.Follows(R.run.state(1n+g,(D.Buf(len,a),R.SBlob{_,n,i,stack})),len,a,cut)
      descend(g,R.blob.room(Item.blob_tag(kind),n,i,stack,Bytes.length(D.Buf(len,a))),len,a,cut,
        Blob.blob(kind,i,n,len,a,cut,stack,cursor,bound),s => h => run(g,s,len,a,cut,limit,env,h))
    case 1n+ +g R.SDone{v,+i,stack}:
      descend(g,(D.Buf(len,a),R.done(stack,v,i)),len,a,cut,Inv.done(stack,v,i,len,a,cut,ready),
        s => h => run(g,s,len,a,cut,limit,env,h))
