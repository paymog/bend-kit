import Base
import ./delimiter-proof.bend as D
import ./blob-rebase-proof.bend as Compact
import ../bytes/hub-proof.bend as Hub
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def prior(+pos: U32,+len: U32,+t: Tree.Tree<U32>) -> String:
  Model.take_s(U32.to_nat(pos),Bytes.to_string(D.Buf(len,t)))

def rest(+pos: U32,+len: U32,+t: Tree.Tree<U32>) -> String:
  Lane.drop_s(U32.to_nat(pos),Bytes.to_string(D.Buf(len,t)))

def length_le(+pos: U32,+width: U32,+len: U32) -> N.le(U32.to_nat(Slice.slice_count(pos,width,len)),U32.to_nat(len)):
  +start = U32.min(pos,len)
  +n = U32.to_nat(len)
  +count = U32.sub(len,start)
  +limit : N.le(U32.to_nat(count),n) = (
    %Equal.sym(Nat,U32.to_nat(count),Nat.sub(n,U32.to_nat(start)),L.u32_sub_nat(len,start,Slice.min_le(pos,len))) : N.le(_,n)
    N.sub_le(n,U32.to_nat(start)))
  N.le_trans(U32.to_nat(Slice.slice_count(pos,width,len)),U32.to_nat(count),n,Slice.min_le(width,count),limit)

def take_all(+p: String,+i: Nat,+w: Nat,room: N.le(String.length(Lane.drop_s(i,p)),w)) ->
    {String.take(String.drop(p,i),w) == Lane.drop_s(i,p) : String}:
  %Equal.sym(String,String.take(String.drop(p,i),w),Model.take_s(w,Lane.drop_s(i,p)),Slice.window_bridge(p,i,w)) : {_ == Lane.drop_s(i,p) : String}
  Model.take_past(w,Lane.drop_s(i,p),room)

def remaining(+pos: U32,+len: U32,+width: U32,+t: Tree.Tree<U32>,+limit: Nat,
    +ca: D.Shape(len,t),+sa: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    +room: N.le(U32.to_nat(len),U32.to_nat(width))) ->
    {Bytes.to_string(D.Buf(Slice.slice_count(pos,width,len),Slice.slice_tree(pos,width,len,t))) == rest(pos,len,t) : String}:
  +p = Bytes.to_string(D.Buf(len,t))
  +i = U32.to_nat(pos)
  +w = U32.to_nat(width)
  +n = U32.to_nat(len)
  +r = String.length(Lane.drop_s(i,p))
  +drop : {r == Nat.sub(n,i) : Nat} = (
    %D.linked_length(len,t,limit,ca,sa,fits) : {r == Nat.sub(_,i) : Nat}
    Model.length_drop(i,p))
  +enough : N.le(r,w) = (%Equal.sym(Nat,r,Nat.sub(n,i),drop) : N.le(_,w); N.le_trans(Nat.sub(n,i),n,w,N.sub_le(n,i),room))
  Equal.trans(String,Bytes.to_string(D.Buf(Slice.slice_count(pos,width,len),Slice.slice_tree(pos,width,len,t))),
    String.take(String.drop(p,i),w),rest(pos,len,t),Hub.slice.string(len,t,pos,width,ca,limit,sa,fits),take_all(p,i,w,enough))

def joined(+i: Nat,+x: String,+tail: String,eq: {tail == Lane.drop_s(i,x) : String}) ->
    {x == Model.take_s(i,x) ++ tail : String}:
  Equal.trans(String,x,Model.take_s(i,x) ++ Lane.drop_s(i,x),Model.take_s(i,x) ++ tail,
    Equal.sym(String,Model.take_s(i,x) ++ Lane.drop_s(i,x),x,Model.take_drop(i,x)),
    Equal.cong(String,String,s => Model.take_s(i,x) ++ s,Lane.drop_s(i,x),tail,
      Equal.sym(String,tail,Lane.drop_s(i,x),eq)))

def split(+pos: U32,+width: U32,+len: U32,+t: Tree.Tree<U32>,+limit: Nat,+ca: D.Shape(len,t),
    +sa: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),room: N.le(U32.to_nat(len),U32.to_nat(width))) ->
    Compact.Compacted<len,t,Slice.slice_count(pos,width,len),Slice.slice_tree(pos,width,len,t),prior(pos,len,t),limit>:
  +i = U32.to_nat(pos)
  +b = Slice.slice_tree(pos,width,len,t)
  +m = Slice.slice_count(pos,width,len)
  +sb = N.lt_of_le_of_lt(Nat.add(U32.to_nat(m),3n),Nat.add(U32.to_nat(len),3n),limit,
    N.add_le_add_right(U32.to_nat(m),U32.to_nat(len),3n,length_le(pos,width,len)),sa)
  Compact.Compacted{ca,Slice.slice_canonical.tree(len,t,pos,width,ca,limit,sa,fits),sa,sb,fits,
    joined(i,Bytes.to_string(D.Buf(len,t)),Bytes.to_string(D.Buf(m,b)),remaining(pos,len,width,t,limit,ca,sa,fits,room))}
