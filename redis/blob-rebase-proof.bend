import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./item-prefix-proof.bend as Item
import ./blob-prefix-proof.bend as Blob
import ./driver-rebase-proof.bend as Driver
import ./rebase-proof.bend as Rebase
import ./rebase-byte-proof.bend as Byte
import ./rebase-search-proof.bend as Search
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Compacted<-old: U32,-a: Tree.Tree<U32>,-len: U32,-b: Tree.Tree<U32>,-prior: String,-limit: Nat> is Data:
  Compacted{ca: {Local.canonical(Local.Bytes{old,Tree.reify(U32,a)}) == True{} : Bool},
    cb: {Local.canonical(Local.Bytes{len,Tree.reify(U32,b)}) == True{} : Bool},
    sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),
    fits: N.le(limit,L.pow2(32n)),content: {Bytes.to_string(D.Buf(old,a)) == prior ++ Bytes.to_string(D.Buf(len,b)) : String}}

def slice(+i: U32,+j: U32,+w: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+prior: String,+limit: Nat,
    +cut: U32,+env: Compacted<old,a,len,b,prior,limit>,prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    +linked: {U32.to_nat(i) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    room: N.le(Nat.add(U32.to_nat(j),U32.to_nat(w)),U32.to_nat(len))) ->
    {Bytes.snd(Bytes.slice(D.Buf(old,a),i,w)) == Bytes.snd(Bytes.slice(D.Buf(len,b),j,w)) : Bytes.Bytes}:
  Compacted{ca,cb,sa,sb,fits,content} = env
  +k = U32.to_nat(cut)
  +x = U32.to_nat(i)
  +y = U32.to_nat(j)
  +span : N.le(k,x) = (%Equal.sym(Nat,x,Nat.add(k,y),linked) : N.le(k,_); N.le_add_right(k,y))
  +offset = Byte.word_offset(i,j,cut,linked)
  %offset : {Bytes.snd(Bytes.slice(D.Buf(old,a),i,w)) == Bytes.snd(Bytes.slice(D.Buf(len,b),_,w)) : Bytes.Bytes}
  Rebase.compacted_slice(cut,i,w,old,a,len,b,prior,limit,ca,cb,sa,sb,fits,content,prefix,span,
    (%Equal.sym(U32,U32.sub(i,cut),j,offset) : N.le(Nat.add(U32.to_nat(_),U32.to_nat(w)),U32.to_nat(len)); room))

def advance(+i: U32,+j: U32,+w: U32,+old: U32,+len: U32,+k: Nat,
    aligned: {U32.to_nat(i) == Nat.add(k,U32.to_nat(j)) : Nat},
    ra: N.le(Nat.add(U32.to_nat(i),U32.to_nat(w)),U32.to_nat(old)),
    rb: N.le(Nat.add(U32.to_nat(j),U32.to_nat(w)),U32.to_nat(len))) ->
    {U32.to_nat(U32.add(i,w)) == Nat.add(k,U32.to_nat(U32.add(j,w))) : Nat}:
  Byte.advance_offset(i,j,w,k,aligned,Driver.below_word(Nat.add(U32.to_nat(i),U32.to_nat(w)),old,ra),
    Driver.below_word(Nat.add(U32.to_nat(j),U32.to_nat(w)),len,rb))

def verb_room(+i: U32,+n: U32,+len: U32,+width: N.le(4n,U32.to_nat(n)),
    room: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len))) ->
    N.le(Nat.add(U32.to_nat(i),4n),U32.to_nat(len)):
  +p = U32.to_nat(i)
  +x = U32.to_nat(n)
  N.le_trans(Nat.add(p,4n),Nat.add(p,x),U32.to_nat(len),N.add_le_add_left(4n,x,p,width),room)

def colon_room(+i: U32,+len: U32,fmt: N.le(Nat.add(U32.to_nat(i),4n),U32.to_nat(len))) ->
    N.le(Nat.add(U32.to_nat(i),3n),U32.to_nat(len)):
  +p = U32.to_nat(i)
  N.le_trans(Nat.add(p,3n),Nat.add(p,4n),U32.to_nat(len),N.add_le_add_left(3n,4n,p,{==}),fmt)

def inside_colon(+i: U32,+len: U32,fmt: N.le(Nat.add(U32.to_nat(i),4n),U32.to_nat(len)),
    add: {U32.to_nat(U32.add(i,3)) == Nat.add(U32.to_nat(i),3n) : Nat}) ->
    N.lt(U32.to_nat(U32.add(i,3)),U32.to_nat(len)):
  +p = U32.to_nat(i)
  +m = U32.to_nat(len)
  %Equal.sym(Nat,U32.to_nat(U32.add(i,3)),Nat.add(p,3n),add) : N.lt(_,m)
  N.lt_of_succ_le(Nat.add(p,3n),m,(%N.add_succ(p,3n) : N.le(_,m); fmt))

def text_room(+i: U32,+n: U32,+len: U32,+width: N.le(4n,U32.to_nat(n)),
    add: {U32.to_nat(U32.add(i,4)) == Nat.add(U32.to_nat(i),4n) : Nat},
    room: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len))) ->
    N.le(Nat.add(U32.to_nat(U32.add(i,4)),U32.to_nat(U32.sub(n,4))),U32.to_nat(len)):
  +p = U32.to_nat(i)
  +x = U32.to_nat(n)
  +m = U32.to_nat(len)
  +r = Nat.sub(x,4n)
  %Equal.sym(Nat,U32.to_nat(U32.add(i,4)),Nat.add(p,4n),add) : N.le(Nat.add(_,U32.to_nat(U32.sub(n,4))),m)
  %Equal.sym(Nat,U32.to_nat(U32.sub(n,4)),r,L.u32_sub_nat(n,4,width)) : N.le(Nat.add(Nat.add(p,4n),_),m)
  %Equal.sym(Nat,Nat.add(Nat.add(p,4n),r),Nat.add(p,Nat.add(4n,r)),N.add_assoc(p,4n,r)) : N.le(_,m)
  %Equal.sym(Nat,Nat.add(4n,r),x,N.add_sub_of_le(4n,x,width)) : N.le(Nat.add(p,_),m)
  room

def literal_room(+i: U32,+w: U32,+k: Nat,+len: U32,exact: {U32.to_nat(w) == k : Nat},
    room: N.le(Nat.add(U32.to_nat(i),k),U32.to_nat(len))) ->
    N.le(Nat.add(U32.to_nat(i),U32.to_nat(w)),U32.to_nat(len)):
  %Equal.sym(Nat,U32.to_nat(w),k,exact) : N.le(Nat.add(U32.to_nat(i),_),U32.to_nat(len))
  room

def verb(ok: Bool,+n: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +prior: String,+limit: Nat,+cut: U32,+env: Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    +linked: {U32.to_nat(i) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    +ra: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(old)),
    +rb: N.le(Nat.add(U32.to_nat(j),U32.to_nat(n)),U32.to_nat(len)),
    test: {U32.is_le(4,n) == ok : Bool}) -> Driver.verb_observations(ok,old,a,len,b,n,i,j):
  match ok:
    case False{}: Unit{}
    case True{}:
      Compacted{ca,cb,sa,sb,fits,content} = env
      +k = U32.to_nat(cut)
      +wide : N.le(4n,U32.to_nat(n)) = (%L.u32_is_le_nat(4,n) : {_ == True{} : Bool}; test)
      +afour = verb_room(i,n,old,wide,ra)
      +bfour = verb_room(j,n,len,wide,rb)
      +athree = colon_room(i,old,afour)
      +bthree = colon_room(j,len,bfour)
      +a3 = literal_room(i,3,3n,old,{==},athree)
      +b3 = literal_room(j,3,3n,len,{==},bthree)
      +a4 = literal_room(i,4,4n,old,{==},afour)
      +b4 = literal_room(j,4,4n,len,{==},bfour)
      +x = U32.add(i,3)
      +y = U32.add(j,3)
      +iu = U32.add(i,4)
      +ju = U32.add(j,4)
      +ia = inside_colon(i,old,afour,Blob.add_bounded(i,3,old,a3))
      +ib = inside_colon(j,len,bfour,Blob.add_bounded(j,3,len,b3))
      +colon = advance(i,j,3,old,len,k,linked,a3,b3)
      +colon_off : {U32.to_nat(x) == Nat.add(String.length(prior),U32.to_nat(y)) : Nat} = (
        %prefix : {U32.to_nat(x) == Nat.add(_,U32.to_nat(y)) : Nat}
        colon)
      +aligned = advance(i,j,4,old,len,k,linked,a4,b4)
      +txt = text_room(j,n,len,wide,Blob.add_bounded(j,4,len,b4),rb)
      +back : Compacted<old,a,len,b,prior,limit> = Compacted{ca,cb,sa,sb,fits,content}
      (ia,ib,Byte.aligned(x,y,prior,old,a,len,b,limit,Blob.shape(old,a,ca),Blob.shape(len,b,cb),sa,sb,fits,content,colon_off,ia,ib),
        slice(i,j,3,old,a,len,b,prior,limit,cut,back,prefix,linked,b3),
        slice(iu,ju,U32.sub(n,4),old,a,len,b,prior,limit,cut,back,prefix,aligned,txt))

def observations(kind: Item.BlobKind,+n: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +prior: String,+limit: Nat,+cut: U32,+env: Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    linked: {U32.to_nat(i) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    ra: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(old)),
    rb: N.le(Nat.add(U32.to_nat(j),U32.to_nat(n)),U32.to_nat(len))) -> Driver.payload(kind,old,a,len,b,n,i,j):
  match kind:
    case Item.VerbatimKind{}: verb(U32.is_le(4,n),n,i,j,old,a,len,b,prior,limit,cut,env,prefix,linked,ra,rb,{==})
    case Item.BulkKind{}: slice(i,j,n,old,a,len,b,prior,limit,cut,env,prefix,linked,rb)
    case Item.ErrorKind{}: slice(i,j,n,old,a,len,b,prior,limit,cut,env,prefix,linked,rb)

def step(+kind: Item.BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +prior: String,+limit: Nat,+cut: U32,+env: Compacted<old,a,len,b,prior,limit>,-stack: List<&1,R.Frame>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    +in_suffix: N.le(U32.to_nat(cut),U32.to_nat(i)),
    safe: N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n))) ->
    {Driver.buffer_shift(D.Buf(len,b),R.blob.room(Item.blob_tag(kind),n,i,stack,(D.Buf(old,a),old)),cut) ==
      R.blob.room(Item.blob_tag(kind),n,U32.sub(i,cut),stack,(D.Buf(len,b),len)) : Bytes.Bytes & R.St}:
  Compacted{ca,cb,sa,sb,fits,content} = env
  +j = U32.sub(i,cut)
  +k = U32.to_nat(cut)
  +linked = Equal.sym(Nat,Nat.add(k,U32.to_nat(j)),U32.to_nat(i),Search.offset_sum(i,cut,k,{==},in_suffix))
  Driver.blob_room(kind,old,a,len,b,cut,n,i,stack,safe,linked,prior,limit,Blob.shape(old,a,ca),Blob.shape(len,b,cb),sa,sb,fits,content,prefix,
    ra => rb => observations(kind,n,i,j,old,a,len,b,prior,limit,cut,Compacted{ca,cb,sa,sb,fits,content},prefix,linked,ra,rb))
