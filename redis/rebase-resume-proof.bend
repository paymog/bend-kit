import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./driver-rebase-proof.bend as Driver
import ./transition-rebase-proof.bend as Step
import ./blob-rebase-proof.bend as Compact
import ./blob-prefix-proof.bend as Blob
import ./head-invariant-proof.bend as Head
import ./ready-rebase-proof.bend as Shift
import ./depth-bound-proof.bend as Depth
import ./run-rebase-proof.bend as Rebase
import ./append-resume-proof.bend as Resume
import ./next-fuel-proof.bend as Next
import ./decoder-entry-proof.bend as Entry
import ./state-view-proof.bend as View
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def extent(+x: String,+y: String,+prior: String,+n: Nat,+m: Nat,+cut: Nat,
    +left: {String.length(x) == n : Nat},+right: {String.length(y) == m : Nat},
    joined: {x == prior ++ y : String},+at: {cut == String.length(prior) : Nat}) -> {n == Nat.add(cut,m) : Nat}:
  %left : {_ == Nat.add(cut,m) : Nat}
  %right : {String.length(x) == Nat.add(cut,_) : Nat}
  %Equal.sym(Nat,cut,String.length(prior),at) : {String.length(x) == Nat.add(_,String.length(y)) : Nat}
  Equal.trans(Nat,String.length(x),String.length(prior ++ y),Nat.add(String.length(prior),String.length(y)),
    Equal.cong(String,Nat,String.length,x,prior ++ y,joined),Packed.length_append(prior,y))

def run(+v: View.State,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,+prior: String,+limit: Nat,
    +env: Compact.Compacted<old,a,len,b,prior,limit>,+prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    +width: N.lt(2n,limit),+ready: Step.Ready(View.state(v),old,cut),+bound: Depth.DepthBound(View.state(v),cut)) ->
    {Driver.buffer_shift(D.Buf(len,b),R.run.state(Entry.next_fuel(old),(D.Buf(old,a),View.state(v))),cut) ==
      R.run.state(Entry.next_fuel(len),(D.Buf(len,b),Driver.shifted(View.state(v),cut))) : Bytes.Bytes & R.St}:
  Compact.Compacted{ca,cb,sa,sb,fits,joined} = env
  +c0 = Blob.shape(old,a,ca)
  +c1 = Blob.shape(len,b,cb)
  +length = extent(Bytes.to_string(D.Buf(old,a)),Bytes.to_string(D.Buf(len,b)),prior,U32.to_nat(old),U32.to_nat(len),U32.to_nat(cut),
    D.linked_length(old,a,limit,c0,sa,fits),D.linked_length(len,b,limit,c1,sb,fits),joined,prefix)
  +within : N.le(U32.to_nat(len),U32.to_nat(old)) = (
    %Equal.sym(Nat,U32.to_nat(old),Nat.add(U32.to_nat(cut),U32.to_nat(len)),length) : N.le(U32.to_nat(len),_)
    N.le_add_left(U32.to_nat(len),U32.to_nat(cut)))
  +f = Entry.next_fuel(old)
  +g = Entry.next_fuel(len)
  -p = D.Buf(len,b)
  -r : Bytes.Bytes & R.St = (p,Driver.shifted(View.state(v),cut))
  -left = Driver.buffer_shift(p,R.run.state(f,(D.Buf(old,a),View.state(v))),cut)
  Equal.trans(Bytes.Bytes & R.St,left,R.run.state(f,r),R.run.state(g,r),
    Rebase.run(f,View.state(v),old,a,len,b,cut,prior,limit,env,prefix,width,ready),
    Resume.enough(g,f,(D.Buf(len,b),Driver.shifted(View.state(v),cut)),Resume.fuel_le(len,old,within),
      Next.halted(Driver.shifted(View.state(v),cut),len,b,0,limit,Head.Env{c1,sb,fits,width},
        Shift.ready(View.state(v),old,len,cut,ready,length),Shift.depth(View.state(v),old,cut,ready,bound))))
