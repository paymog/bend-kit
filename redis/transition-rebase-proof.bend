import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./driver-rebase-proof.bend as Driver
import ./head-step-rebase-proof.bend as Head
import ./line-step-rebase-proof.bend as Line
import ./blob-rebase-proof.bend as Blob
import ./item-prefix-proof.bend as Item
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Cursor<-i: U32,-len: U32,-cut: U32> is Data:
  Cursor{lower: N.le(U32.to_nat(cut),U32.to_nat(i)),upper: N.le(U32.to_nat(i),U32.to_nat(len))}

type BlobReady<-k: U32,-n: U32,-i: U32,-len: U32,-cut: U32> is Type:
  BlobReady{kind: Item.BlobKind,tag: {Item.blob_tag(kind) == k : U32},
    bound: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n)),cursor: Cursor<i,len,cut>}

type LineReady<-t: U32,-i: U32,-scan: U32,-len: U32,-cut: U32> is Type:
  LineReady{inside: N.lt(U32.to_nat(i),U32.to_nat(len)),start: N.le(U32.to_nat(cut),U32.to_nat(i)),
    look: N.le(U32.to_nat(U32.add(i,1)),U32.to_nat(scan)),
    cap: N.le(U32.to_nat(scan),U32.to_nat(U32.max(U32.add(i,1),U32.sub(len,1)))),known: {R.known(t) == True{} : Bool}}

def Ready(st: R.St,+len: U32,+cut: U32) -> Type:
  match st:
    case R.SHead{+i,stack}: Cursor<i,len,cut>
    case R.SLine{+t,+i,+scan,stack}: LineReady<t,i,scan,len,cut>
    case R.SDone{v,+i,stack}: Cursor<i,len,cut>
    case R.SOk{v,+i}: Cursor<i,len,cut>
    case R.SWait{s}: Ready(s,len,cut)
    case R.SBlob{+k,+n,+i,stack}: BlobReady<k,n,i,len,cut>
    case _: Unit

# One active step of run.state. Terminal and suspended states stay put.
def step(st: R.St,b: Bytes.Bytes) -> Bytes.Bytes & R.St:
  match st:
    case R.SHead{+i,stack}: R.head(i,stack,R.byte(b,i))
    case R.SLine{+t,+i,+scan,stack}: R.head.eol(t,i,stack,Bytes.find.from(b,"\r\n",scan))
    case R.SBlob{+k,+n,+i,stack}: R.blob.room(k,n,i,stack,Bytes.length(b))
    case R.SDone{v,+i,stack}: (b,R.done(stack,v,i))
    case _: (b,st)

def rebase(st: R.St,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,env: Blob.Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},width: N.lt(2n,limit),ready: Ready(st,old,cut)) ->
    {Driver.buffer_shift(D.Buf(len,b),step(st,D.Buf(old,a)),cut) == step(Driver.shifted(st,cut),D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match st:
    case R.SHead{+i,stack}:
      Cursor{lower,upper} = ready
      Head.head(i,old,a,len,b,cut,prior,limit,stack,env,prefix,lower,width)
    case R.SLine{+t,+i,+scan,stack}:
      LineReady{inside,start,look,cap,known} = ready
      Line.line(t,i,scan,old,a,len,b,cut,prior,limit,stack,env,prefix,start,width,inside,look,known)
    case R.SBlob{+k,+n,+i,stack}:
      BlobReady{kind,tag,bound,cursor} = ready
      Cursor{start,upper} = cursor
      %tag :
        {Driver.buffer_shift(D.Buf(len,b),R.blob.room(_,n,i,stack,(D.Buf(old,a),old)),cut) ==
          R.blob.room(_,n,U32.sub(i,cut),stack,(D.Buf(len,b),len)) : Bytes.Bytes & R.St}
      Blob.step(kind,n,i,old,a,len,b,prior,limit,cut,env,stack,prefix,start,bound)
    case R.SDone{v,+i,stack}:
      Equal.cong(R.St,Bytes.Bytes & R.St,s => (D.Buf(len,b),s),Driver.shifted(R.done(stack,v,i),cut),
        R.done(stack,v,U32.sub(i,cut)),Driver.done(stack,v,i,cut))
    case R.SWait{state}: {==}
    case R.SOk{v,i}: {==}
    case R.SMore{}: {==}
    case R.SBad{}: {==}
