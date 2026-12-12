import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./line-rebase-proof.bend as Line
import ./line-prefix-proof.bend as Tags
import ./blob-rebase-proof.bend as Compact
import ./driver-rebase-proof.bend as Driver
import ./numeric-prefix-proof.bend as Num
import ./length-range-proof.bend as Count
import ./item-prefix-proof.bend as Item
import ./head-rebase-proof.bend as Head
import ./rebase-byte-proof.bend as Byte
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def nil_case(+k: U32,+x: U32,+y: U32,+cut: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    -stack: List<&1,R.Frame>,at: {U32.sub(x,cut) == y : U32}) ->
    {Driver.buffer_shift(D.Buf(len,b),(D.Buf(old,a),R.null.st(U32.is_eq(k,0),x,stack)),cut) ==
      (D.Buf(len,b),R.null.st(U32.is_eq(k,0),y,stack)) : Bytes.Bytes & R.St}:
  +null = U32.is_eq(k,0)
  %at : {(D.Buf(len,b),Driver.shifted(R.null.st(null,x,stack),cut)) == (D.Buf(len,b),R.null.st(null,_,stack)) : Bytes.Bytes & R.St}
  Equal.cong(R.St,Bytes.Bytes & R.St,t => (D.Buf(len,b),t),Driver.shifted(R.null.st(null,x,stack),cut),
    R.null.st(null,U32.sub(x,cut),stack),Line.null(null,x,cut,stack))

def count_case(nil: Bool,bad: Bool,+kind: Item.BlobKind,+num: R.Num,+x: U32,+y: U32,+cut: U32,
    +old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,
    env: Compact.Compacted<old,a,len,b,prior,limit>,prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    in_suffix: N.le(U32.to_nat(cut),U32.to_nat(x)),at: {U32.sub(x,cut) == y : U32},
    is_nil: {U32.is_eq(R.len.of(num),4294967295) == nil : Bool},+is_bad: {U32.is_eq(R.len.of(num),4294967294) == bad : Bool}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.blob.nil(nil,Item.blob_tag(kind),R.len.of(num),x,stack,D.Buf(old,a)),cut) ==
      R.blob.nil(nil,Item.blob_tag(kind),R.len.of(num),y,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match nil bad:
    case True{} _: nil_case(Item.blob_tag(kind),x,y,cut,old,a,len,b,stack,at)
    case False{} True{}:
      +k = Item.blob_tag(kind)
      +n = R.len.of(num)
      %Equal.sym(Bool,U32.is_eq(n,4294967294),True{},is_bad) :
        {Driver.buffer_shift(D.Buf(len,b),R.blob.bad(_,k,n,x,stack,D.Buf(old,a)),cut) ==
          R.blob.bad(_,k,n,y,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}
      {==}
    case False{} False{}:
      +k = Item.blob_tag(kind)
      +n = R.len.of(num)
      +safe = Count.live(num,is_nil,is_bad)
      %Equal.sym(Bool,U32.is_eq(n,4294967294),False{},is_bad) :
        {Driver.buffer_shift(D.Buf(len,b),R.blob.bad(_,k,n,x,stack,D.Buf(old,a)),cut) ==
          R.blob.bad(_,k,n,y,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}
      %at : {Driver.buffer_shift(D.Buf(len,b),R.blob.room(k,n,x,stack,(D.Buf(old,a),old)),cut) ==
        R.blob.room(k,n,_,stack,(D.Buf(len,b),len)) : Bytes.Bytes & R.St}
      Compact.step(kind,n,x,old,a,len,b,prior,limit,cut,env,stack,prefix,in_suffix,safe)

def complete_at(+kind: Item.BlobKind,+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Compact.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},at: {U32.sub(U32.add(e,2),cut) == U32.add(j,2) : U32},
    inside: N.le(U32.to_nat(cut),U32.to_nat(U32.add(e,2))),span: Line.Span<s,e,i,j,old,len,cut>) ->
    {Driver.buffer_shift(D.Buf(len,b),R.blob.st(Item.blob_tag(kind),U32.add(e,2),stack,R.num(D.Buf(old,a),s,e)),cut) ==
      R.blob.st(Item.blob_tag(kind),U32.add(j,2),stack,R.num(D.Buf(len,b),i,j)) : Bytes.Bytes & R.St}:
  +tag = Item.blob_tag(kind)
  +x = U32.add(e,2)
  +y = U32.add(j,2)
  +u = Num.take_num(R.num(D.Buf(old,a),s,e))
  +v = Num.take_num(R.num(D.Buf(len,b),i,j))
  +n = R.len.of(u)
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(old,a),s,e),(D.Buf(old,a),u),Num.num_pair(old,a,s,e)) :
    {Driver.buffer_shift(D.Buf(len,b),R.blob.st(tag,x,stack,_),cut) == R.blob.st(tag,y,stack,R.num(D.Buf(len,b),i,j)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,b),i,j),(D.Buf(len,b),v),Num.num_pair(len,b,i,j)) :
    {Driver.buffer_shift(D.Buf(len,b),R.blob.st(tag,x,stack,(D.Buf(old,a),u)),cut) == R.blob.st(tag,y,stack,_) : Bytes.Bytes & R.St}
  %Line.same_num(s,e,i,j,old,a,len,b,cut,prior,limit,env,prefix,span) :
    {Driver.buffer_shift(D.Buf(len,b),R.blob.st(tag,x,stack,(D.Buf(old,a),u)),cut) ==
      R.blob.st(tag,y,stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  count_case(U32.is_eq(n,4294967295),U32.is_eq(n,4294967294),kind,u,x,y,cut,old,a,len,b,prior,limit,stack,env,prefix,inside,at,{==},{==})

def complete(+kind: Item.BlobKind,+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Compact.Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},span: Line.Span<s,e,i,j,old,len,cut>) ->
    {Driver.buffer_shift(D.Buf(len,b),R.blob.st(Item.blob_tag(kind),U32.add(e,2),stack,R.num(D.Buf(old,a),s,e)),cut) ==
      R.blob.st(Item.blob_tag(kind),U32.add(j,2),stack,R.num(D.Buf(len,b),i,j)) : Bytes.Bytes & R.St}:
  Line.Span{first,+last,oa,ob,+ra,+rb} = span
  +x = U32.add(e,2)
  +y = U32.add(j,2)
  +k = U32.to_nat(cut)
  +aligned = Compact.advance(e,j,2,old,len,k,last,Compact.literal_room(e,2,2n,old,{==},ra),Compact.literal_room(j,2,2n,len,{==},rb))
  +in_suffix : N.le(k,U32.to_nat(x)) = (
    %Equal.sym(Nat,U32.to_nat(x),Nat.add(k,U32.to_nat(y)),aligned) : N.le(k,_)
    N.le_add_right(k,U32.to_nat(y)))
  complete_at(kind,s,e,i,j,old,a,len,b,cut,prior,limit,stack,env,prefix,Byte.word_offset(x,y,cut,aligned),in_suffix,
    Line.Span{first,last,oa,ob,ra,rb})

def item(kind: Item.BlobKind,+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Compact.Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},span: Line.Span<s,e,i,j,old,len,cut>) ->
    {Driver.buffer_shift(D.Buf(len,b),R.item(Tags.blob_byte(kind),s,e,D.Buf(old,a),stack),cut) ==
      R.item(Tags.blob_byte(kind),i,j,D.Buf(len,b),stack) : Bytes.Bytes & R.St}:
  match kind:
    case Item.BulkKind{}: complete(Item.BulkKind{},s,e,i,j,old,a,len,b,cut,prior,limit,stack,env,prefix,span)
    case Item.ErrorKind{}: complete(Item.ErrorKind{},s,e,i,j,old,a,len,b,cut,prior,limit,stack,env,prefix,span)
    case Item.VerbatimKind{}: complete(Item.VerbatimKind{},s,e,i,j,old,a,len,b,cut,prior,limit,stack,env,prefix,span)

def header(+kind: Item.BlobKind,+pos: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Compact.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    in_pos: N.le(U32.to_nat(cut),U32.to_nat(pos)),in_scan: N.le(U32.to_nat(cut),U32.to_nat(scan)),width: N.lt(2n,limit),
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(U32.sub(pos,cut)),U32.to_nat(len)),
    oa: N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan)),
    ob: N.le(U32.to_nat(U32.add(U32.sub(pos,cut),1)),U32.to_nat(U32.sub(scan,cut)))) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(Tags.blob_byte(kind),pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
      R.head.eol(Tags.blob_byte(kind),U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}:
  Head.header(Tags.blob_byte(kind),pos,scan,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,oa,ob,
    j => span => item(kind,U32.add(pos,1),U32.add(cut,j),U32.add(U32.sub(pos,cut),1),j,old,a,len,b,cut,prior,limit,stack,env,prefix,span))
