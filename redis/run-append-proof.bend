import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./transition-rebase-proof.bend as Step
import ./transition-invariant-proof.bend as Inv
import ./head-invariant-proof.bend as HInv
import ./head-step-append-proof.bend as Head
import ./blob-step-append-proof.bend as Move
import ./blob-prefix-proof.bend as Blob
import ./blob-invariant-proof.bend as BInv
import ./item-prefix-proof.bend as Item
import ./run-fuel-proof.bend as Fuel
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

type Replay<-before: Bytes.Bytes,-after: Bytes.Bytes,-left: Bytes.Bytes & R.St,-right: Bytes.Bytes & R.St> is Type:
  Unchanged{exact: {D.replace_buffer(after,left) == right : Bytes.Bytes & R.St}}
  Resumed{-state: R.St,fuel: Nat,waiting: {Move.waiting(state) == True{} : Bool},parked: {left == (before,state) : Bytes.Bytes & R.St},
    replay: {right == R.run.state(fuel,(after,state)) : Bytes.Bytes & R.St}}

def shape(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit)) -> HInv.Env<old,a,limit>:
  Blob.Extension{ca,cb,sa,sb,fits,extends,joined} = env
  HInv.Env{Blob.shape(old,a,ca),sa,fits,width}

def parked(f: Nat,+extra: Nat,-before: Bytes.Bytes,-after: Bytes.Bytes,-left: Bytes.Bytes & R.St,-right: Bytes.Bytes & R.St,
    -state: R.St,waiting: {Move.waiting(state) == True{} : Bool},exact: {left == (before,R.SWait{state}) : Bytes.Bytes & R.St},
    resume: @+g: Nat -> {R.run.state(g,right) == R.run.state(1n+g,(after,state)) : Bytes.Bytes & R.St},
    end: {Fuel.halted(f,left) == True{} : Bool}) ->
    Replay<before,after,R.run.state(f,left),R.run.state(Nat.add(f,extra),right)>:
  match f:
    case 0n: Empty.absurd(Replay<before,after,R.run.state(0n,left),R.run.state(extra,right)>,Fuel.contradiction(end))
    case 1n+ +g:
      %Equal.sym(Bytes.Bytes & R.St,left,(before,R.SWait{state}),exact) :
        Replay<before,after,R.run.state(1n+g,_),R.run.state(Nat.add(1n+g,extra),right)>
      Resumed{state,1n+Nat.add(1n+g,extra),waiting,{==},resume(Nat.add(1n+g,extra))}

def descend(+f: Nat,+extra: Nat,-left: Bytes.Bytes & R.St,-right: Bytes.Bytes & R.St,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,
    action: Move.Move<D.Buf(old,a),D.Buf(len,b),left,right>,proof: Inv.Follows(left,old,a,cut),end: {Fuel.halted(f,left) == True{} : Bool},
    rest: @s: R.St -> Step.Ready(s,old,cut) -> {Fuel.halted(f,(D.Buf(old,a),s)) == True{} : Bool} ->
      Replay<D.Buf(old,a),D.Buf(len,b),R.run.state(f,(D.Buf(old,a),s)),R.run.state(Nat.add(f,extra),(D.Buf(len,b),s))>) ->
    Replay<D.Buf(old,a),D.Buf(len,b),R.run.state(f,left),R.run.state(Nat.add(f,extra),right)>:
  match action:
    case Move.Parked{p,waiting,exact,resume}: parked(f,extra,D.Buf(old,a),D.Buf(len,b),left,right,p,waiting,exact,resume,end)
    case Move.Same{same}:
      (s,(+exact,ready)) = proof
      -p = D.Buf(old,a)
      -q = D.Buf(len,b)
      -pair1 : Bytes.Bytes & R.St = (p,s)
      -pair2 : Bytes.Bytes & R.St = (q,s)
      +halt : {Fuel.halted(f,pair1) == True{} : Bool} = (%exact : {Fuel.halted(f,_) == True{} : Bool}; end)
      +eq : {pair2 == right : Bytes.Bytes & R.St} = (%exact : {D.replace_buffer(q,_) == right : Bytes.Bytes & R.St}; same)
      %Equal.sym(Bytes.Bytes & R.St,left,pair1,exact) : Replay<p,q,R.run.state(f,_),R.run.state(Nat.add(f,extra),right)>
      %eq : Replay<p,q,R.run.state(f,pair1),R.run.state(Nat.add(f,extra),_)>
      rest(s,ready,halt)

def run(f: Nat,st: R.St,+extra: Nat,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,
    +tail: String,+count: Nat,+limit: Nat,+env: Blob.Extension<old,a,len,b,tail,limit>,
    +width: N.lt(2n,limit),+nonempty: {String.length(tail) == 1n+count : Nat},ready: Step.Ready(st,old,cut),
    end: {Fuel.halted(f,(D.Buf(old,a),st)) == True{} : Bool}) ->
    Replay<D.Buf(old,a),D.Buf(len,b),R.run.state(f,(D.Buf(old,a),st)),R.run.state(Nat.add(f,extra),(D.Buf(len,b),st))>:
  match f st:
    case 0n s: Empty.absurd(Replay<D.Buf(old,a),D.Buf(len,b),R.run.state(0n,(D.Buf(old,a),s)),R.run.state(extra,(D.Buf(len,b),s))>,Fuel.contradiction(end))
    case 1n+_ R.SOk{v,i}: Unchanged{{==}}
    case 1n+_ R.SWait{s}: Unchanged{{==}}
    case 1n+_ R.SBad{}: Unchanged{{==}}
    case 1n+_ R.SMore{}: Unchanged{{==}}
    case 1n+ +g R.SHead{+i,stack}:
      -l = R.head(i,stack,R.byte(D.Buf(old,a),i))
      -r = R.head(i,stack,R.byte(D.Buf(len,b),i))
      descend(g,extra,l,r,old,a,len,b,cut,Head.head(i,old,a,len,b,tail,count,limit,stack,env,width,nonempty),
        HInv.head(i,old,a,cut,limit,stack,shape(old,a,len,b,tail,limit,env,width),ready),end,
        s => h => e => run(g,s,extra,old,a,len,b,cut,tail,count,limit,env,width,nonempty,h,e))
    case 1n+ +g R.SLine{+t,+i,+s,stack}:
      Step.LineReady{+inside,start,+look,+cap,+known} = ready
      -l = R.head.eol(t,i,stack,Bytes.find.from(D.Buf(old,a),"\r\n",s))
      -r = R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",s))
      descend(g,extra,l,r,old,a,len,b,cut,Head.line(t,i,s,old,a,len,b,tail,count,limit,stack,env,width,inside,nonempty,look,cap,known),
        HInv.line(t,i,s,old,a,cut,limit,stack,shape(old,a,len,b,tail,limit,env,width),Step.LineReady{inside,start,look,cap,known}),end,
        s1 => h => e => run(g,s1,extra,old,a,len,b,cut,tail,count,limit,env,width,nonempty,h,e))
    case 1n+ +g R.SBlob{+k,+n,+i,stack}:
      Step.BlobReady{+kind,+tag,+bound,cursor} = ready
      +ty = Item.blob_tag(kind)
      %tag : Replay<D.Buf(old,a),D.Buf(len,b),R.run.state(1n+g,(D.Buf(old,a),R.SBlob{_,n,i,stack})),
        R.run.state(Nat.add(1n+g,extra),(D.Buf(len,b),R.SBlob{_,n,i,stack}))>
      -l = R.blob.room(ty,n,i,stack,Bytes.length(D.Buf(old,a)))
      -r = R.blob.room(ty,n,i,stack,Bytes.length(D.Buf(len,b)))
      +stop : {Fuel.halted(1n+g,(D.Buf(old,a),R.SBlob{ty,n,i,stack})) == True{} : Bool} = (
        %Equal.sym(U32,ty,k,tag) : {Fuel.halted(1n+g,(D.Buf(old,a),R.SBlob{_,n,i,stack})) == True{} : Bool}
        end)
      descend(g,extra,l,r,old,a,len,b,cut,Move.blob(kind,n,i,old,a,len,b,tail,limit,stack,env,bound),
        BInv.blob(kind,i,n,old,a,cut,stack,cursor,bound),stop,
        s => h => e => run(g,s,extra,old,a,len,b,cut,tail,count,limit,env,width,nonempty,h,e))
    case 1n+ +g R.SDone{v,+i,stack}:
      -l : Bytes.Bytes & R.St = (D.Buf(old,a),R.done(stack,v,i))
      -r : Bytes.Bytes & R.St = (D.Buf(len,b),R.done(stack,v,i))
      descend(g,extra,l,r,old,a,len,b,cut,Move.Same{{==}},Inv.done(stack,v,i,old,a,cut,ready),end,
        s => h => e => run(g,s,extra,old,a,len,b,cut,tail,count,limit,env,width,nonempty,h,e))
