import Base
import ./delimiter-proof.bend as D
import ./blob-rebase-proof.bend as Compact
import ./blob-prefix-proof.bend as Blob
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../bytes/append-proof.bend as Packed
import ../bytes/decimal-proof.bend as Word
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

def drop_fits(+p: String,+i: Nat,+n: Nat,+w: Nat,length: {String.length(p) == n : Nat},room: N.le(n,w)) ->
    N.le(String.length(Lane.drop_s(i,p)),w):
  +r = String.length(Lane.drop_s(i,p))
  +m = Nat.sub(n,i)
  +drop = Equal.trans(Nat,r,Nat.sub(String.length(p),i),m,Model.length_drop(i,p),
    Equal.cong(Nat,Nat,x => Nat.sub(x,i),String.length(p),n,length))
  %Equal.sym(Nat,r,m,drop) : N.le(_,w)
  N.le_trans(m,n,w,N.sub_le(n,i),room)

def remaining_text(+p: String,+source: String,+i: Nat,+w: Nat,+n: Nat,
    len: {String.length(p) == n : Nat},room: N.le(n,w),
    slice: {source == String.take(String.drop(p,i),w) : String}) -> {source == Lane.drop_s(i,p) : String}:
  Equal.trans(String,source,String.take(String.drop(p,i),w),Lane.drop_s(i,p),slice,take_all(p,i,w,drop_fits(p,i,n,w,len,room)))

def remaining(+pos: U32,+len: U32,+width: U32,+t: Tree.Tree<U32>,+limit: Nat,
    +ca: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    +sa: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    +room: N.le(U32.to_nat(len),U32.to_nat(width))) ->
    {Bytes.to_string(D.Buf(Slice.slice_count(pos,width,len),Slice.slice_tree(pos,width,len,t))) == rest(pos,len,t) : String}:
  +p = Bytes.to_string(D.Buf(len,t))
  +i = U32.to_nat(pos)
  +w = U32.to_nat(width)
  remaining_text(p,Bytes.to_string(D.Buf(Slice.slice_count(pos,width,len),Slice.slice_tree(pos,width,len,t))),
    i,w,U32.to_nat(len),D.linked_length(len,t,limit,Blob.shape(len,t,ca),sa,fits),room,Hub.slice.string(len,t,pos,width,ca,limit,sa,fits))

def joined(+i: Nat,+x: String,+tail: String,eq: {tail == Lane.drop_s(i,x) : String}) ->
    {x == Model.take_s(i,x) ++ tail : String}:
  Equal.trans(String,x,Model.take_s(i,x) ++ Lane.drop_s(i,x),Model.take_s(i,x) ++ tail,
    Equal.sym(String,Model.take_s(i,x) ++ Lane.drop_s(i,x),x,Model.take_drop(i,x)),
    Equal.cong(String,String,s => Model.take_s(i,x) ++ s,Lane.drop_s(i,x),tail,
      Equal.sym(String,tail,Lane.drop_s(i,x),eq)))

def split(+pos: U32,+width: U32,+len: U32,+t: Tree.Tree<U32>,+limit: Nat,
    +ca: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    +sa: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),room: N.le(U32.to_nat(len),U32.to_nat(width))) ->
    Compact.Compacted<len,t,Slice.slice_count(pos,width,len),Slice.slice_tree(pos,width,len,t),prior(pos,len,t),limit>:
  +i = U32.to_nat(pos)
  +b = Slice.slice_tree(pos,width,len,t)
  +m = Slice.slice_count(pos,width,len)
  +sb = N.lt_of_le_of_lt(Nat.add(U32.to_nat(m),3n),Nat.add(U32.to_nat(len),3n),limit,
    N.add_le_add_right(U32.to_nat(m),U32.to_nat(len),3n,length_le(pos,width,len)),sa)
  Compact.Compacted{ca,Slice.slice_canonical.tree(len,t,pos,width,ca,limit,sa,fits),sa,sb,fits,
    joined(i,Bytes.to_string(D.Buf(len,t)),Bytes.to_string(D.Buf(m,b)),remaining(pos,len,width,t,limit,ca,sa,fits,room))}

def drop_append_short(+i: Nat,+a: String,+b: String,within: N.le(i,String.length(a))) ->
    {Lane.drop_s(i,a ++ b) == Lane.drop_s(i,a) ++ b : String}:
  +left = Lane.drop_s(i,a)
  +n = Nat.sub(i,String.length(a))
  Equal.trans(String,Lane.drop_s(i,a ++ b),left ++ Lane.drop_s(n,b),left ++ b,Model.drop_append(i,a,b),
    Equal.cong(Nat,String,x => left ++ Lane.drop_s(x,b),n,0n,N.sub_eq_zero_of_le(i,String.length(a),within)))

def take_append_short(+i: Nat,+a: String,+b: String,within: N.le(i,String.length(a))) ->
    {Model.take_s(i,a ++ b) == Model.take_s(i,a) : String}:
  +left = Model.take_s(i,a)
  +n = Nat.sub(i,String.length(a))
  Equal.trans(String,Model.take_s(i,a ++ b),left ++ Model.take_s(n,b),left,Model.take_append(i,a,b),
    Equal.trans(String,left ++ Model.take_s(n,b),left ++ "",left,
      Equal.cong(Nat,String,x => left ++ Model.take_s(x,b),n,0n,N.sub_eq_zero_of_le(i,String.length(a),within)),
      Packed.append_nil(left)))

def word_le(+a: U32,+b: U32,h: {U32.is_le(a,b) == True{} : Bool}) -> N.le(U32.to_nat(a),U32.to_nat(b)):
  Equal.trans(Bool,Nat.is_le(U32.to_nat(a),U32.to_nat(b)),U32.is_le(a,b),True{},
    Equal.sym(Bool,U32.is_le(a,b),Nat.is_le(U32.to_nat(a),U32.to_nat(b)),L.u32_is_le_nat(a,b)),h)

# Keep the maximum word abstract until after transport, avoiding bendlang/bend#1071.
def wide(+len: U32,+w: U32,eq: {w == 4294967295 : U32}) -> N.le(U32.to_nat(len),U32.to_nat(w)):
  word_le(len,w,Equal.trans(Bool,U32.is_le(len,w),U32.is_le(len,4294967295),True{},
    Equal.cong(U32,Bool,x => U32.is_le(len,x),w,4294967295,eq),Word.u32_le_max(len)))

def prior_length(+pos: U32,+len: U32,+t: Tree.Tree<U32>,+limit: Nat,+ca: D.Shape(len,t),
    +sa: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),inside: N.le(U32.to_nat(pos),U32.to_nat(len))) ->
    {U32.to_nat(pos) == String.length(prior(pos,len,t)) : Nat}:
  +p = Bytes.to_string(D.Buf(len,t))
  +i = U32.to_nat(pos)
  +len_eq = D.linked_length(len,t,limit,ca,sa,fits)
  +le : N.le(i,String.length(p)) = (%Equal.sym(Nat,String.length(p),U32.to_nat(len),len_eq) : N.le(i,_); inside)
  Equal.sym(Nat,String.length(prior(pos,len,t)),i,Model.length_take(i,p,le))
