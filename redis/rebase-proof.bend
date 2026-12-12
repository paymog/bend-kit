import Base
import ./delimiter-proof.bend as D
import ./payload-prefix-proof.bend as Payload
import ./blob-prefix-proof.bend as Blob
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def drop_offset(+i: Nat,+prior: String,+pending: String, in_suffix: N.le(String.length(prior),i)) ->
    {String.drop(prior ++ pending,i) == String.drop(pending,Nat.sub(i,String.length(prior))) : String}:
  +j = Nat.sub(i,String.length(prior))
  +d = Lane.drop_s(j,pending)
  %Equal.sym(String,String.drop(prior ++ pending,i),Lane.drop_s(i,prior ++ pending),Slice.drop_bridge(prior ++ pending,i)) :
    {_ == String.drop(pending,j) : String}
  %Equal.sym(String,String.drop(pending,j),d,Slice.drop_bridge(pending,j)) : {Lane.drop_s(i,prior ++ pending) == _ : String}
  %Equal.sym(String,Lane.drop_s(i,prior ++ pending),Lane.drop_s(i,prior) ++ d,Model.drop_append(i,prior,pending)) : {_ == d : String}
  %Equal.sym(String,Lane.drop_s(i,prior),SNil{},Lane.drop_past(i,prior,in_suffix)) : {_ ++ d == d : String}
  {==}

def aligned_text(+p: String,+q: String,+prior: String,+pending: String,+tail: String,+i: Nat,+cut: Nat,+width: Nat,
    before: {p == prior ++ pending : String}, after: {q == pending ++ tail : String},
    +offset: {cut == String.length(prior) : Nat}, in_suffix: N.le(cut,i), room: N.le(Nat.add(Nat.sub(i,cut),width),String.length(pending))) ->
    {String.take(String.drop(p,i),width) == String.take(String.drop(q,Nat.sub(i,cut)),width) : String}:
  +j = Nat.sub(i,cut)
  +cut_ok : N.le(String.length(prior),i) = (%offset : N.le(_,i); in_suffix)
  +old = String.take(String.drop(prior ++ pending,i),width)
  +start = String.take(String.drop(pending,j),width)
  %Equal.sym(String,p,prior ++ pending,before) : {String.take(String.drop(_,i),width) == String.take(String.drop(q,j),width) : String}
  +rel : {String.drop(prior ++ pending,i) == String.drop(pending,j) : String} = (
    %Equal.sym(Nat,cut,String.length(prior),offset) : {String.drop(prior ++ pending,i) == String.drop(pending,Nat.sub(i,_)) : String}
    drop_offset(i,prior,pending,cut_ok))
  Equal.trans(String,old,start,String.take(String.drop(q,j),width),
    Equal.cong(String,String,s => String.take(s,width),String.drop(prior ++ pending,i),String.drop(pending,j),rel),
    Payload.append_window(pending,q,tail,j,width,after,room))

def aligned_slice(+cut: U32,+i: U32,+width: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +prior: String,+pending: String,+tail: String,+limit: Nat,
    ca: {Local.canonical(Local.Bytes{old,Tree.reify(U32,a)}) == True{} : Bool},
    cb: {Local.canonical(Local.Bytes{len,Tree.reify(U32,b)}) == True{} : Bool},
    sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    before: {Bytes.to_string(D.Buf(old,a)) == prior ++ pending : String},
    after: {Bytes.to_string(D.Buf(len,b)) == pending ++ tail : String},
    offset: {U32.to_nat(cut) == String.length(prior) : Nat},+in_suffix: N.le(U32.to_nat(cut),U32.to_nat(i)),
    room: N.le(Nat.add(Nat.sub(U32.to_nat(i),U32.to_nat(cut)),U32.to_nat(width)),String.length(pending))) ->
    {Bytes.snd(Bytes.slice(D.Buf(old,a),i,width)) == Bytes.snd(Bytes.slice(D.Buf(len,b),U32.sub(i,cut),width)) : Bytes.Bytes}:
  +p = Bytes.to_string(D.Buf(old,a))
  +q = Bytes.to_string(D.Buf(len,b))
  +x = U32.to_nat(i)
  +c = U32.to_nat(cut)
  +w = U32.to_nat(width)
  +j = U32.sub(i,cut)
  +j_nat = U32.to_nat(j)
  +eq_j = L.u32_sub_nat(i,cut,in_suffix)
  +text : {String.take(String.drop(p,x),w) == String.take(String.drop(q,j_nat),w) : String} = (
    %Equal.sym(Nat,j_nat,Nat.sub(x,c),eq_j) : {String.take(String.drop(p,x),w) == String.take(String.drop(q,_),w) : String}
    aligned_text(p,q,prior,pending,tail,x,c,w,before,after,offset,in_suffix,room))
  Payload.equal_text(String.take(String.drop(p,x),w),String.take(String.drop(q,j_nat),w),
    Bytes.snd(Bytes.slice(D.Buf(old,a),i,width)),Bytes.snd(Bytes.slice(D.Buf(len,b),j,width)),
    Payload.copied(i,width,old,a,limit,ca,sa,fits),Payload.copied(j,width,len,b,limit,cb,sb,fits),text)

def compacted_slice(+cut: U32,+i: U32,+width: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +prior: String,+limit: Nat,
    +ca: {Local.canonical(Local.Bytes{old,Tree.reify(U32,a)}) == True{} : Bool},
    +cb: {Local.canonical(Local.Bytes{len,Tree.reify(U32,b)}) == True{} : Bool},
    +sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),+sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),
    content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String},
    offset: {U32.to_nat(cut) == String.length(prior) : Nat},+in_suffix: N.le(U32.to_nat(cut),U32.to_nat(i)),
    room: N.le(Nat.add(U32.to_nat(U32.sub(i,cut)),U32.to_nat(width)),U32.to_nat(len))) ->
    {Bytes.snd(Bytes.slice(D.Buf(old,a),i,width)) == Bytes.snd(Bytes.slice(D.Buf(len,b),U32.sub(i,cut),width)) : Bytes.Bytes}:
  +q = Bytes.to_string(D.Buf(len,b))
  +x = U32.to_nat(i)
  +c = U32.to_nat(cut)
  +w = U32.to_nat(width)
  +n = U32.to_nat(len)
  aligned_slice(cut,i,width,old,a,len,b,prior,q,SNil{},limit,ca,cb,sa,sb,fits,content,
    Equal.sym(String,q ++ SNil{},q,Packed.append_nil(q)),offset,in_suffix,
    (%Equal.sym(Nat,String.length(q),n,D.linked_length(len,b,limit,Blob.shape(len,b,cb),sb,fits)) : N.le(Nat.add(Nat.sub(x,c),w),_)
     %L.u32_sub_nat(i,cut,in_suffix) : N.le(Nat.add(_,w),n)
     room))
