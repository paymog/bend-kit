import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./item-prefix-proof.bend as Item
import ./numeric-prefix-proof.bend as Num
import ./blob-prefix-proof.bend as Blob
import ../bytes/search-proof.bend as Search
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Line is Data:
  SimpleLine{}
  ErrorLine{}
  DoubleLine{}
  BigNumLine{}
  IntegerLine{}
  NullLine{}
  BooleanLine{}
  ArrayLine{}
  MapLine{}
  SetLine{}
  AttrLine{}
  PushLine{}

def tag(kind: Line) -> U32:
  match kind:
    case SimpleLine{}: 43
    case ErrorLine{}: 45
    case DoubleLine{}: 44
    case BigNumLine{}: 40
    case IntegerLine{}: 58
    case NullLine{}: 95
    case BooleanLine{}: 35
    case ArrayLine{}: 42
    case MapLine{}: 37
    case SetLine{}: 126
    case AttrLine{}: 124
    case PushLine{}: 62

def same_num(+s: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    env: Blob.Extension<old,a,len,b,tail,limit>,start: N.le(U32.to_nat(s),U32.to_nat(e)),end: N.lt(U32.to_nat(e),U32.to_nat(old))) ->
    {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),s,e)) : R.Num}:
  Blob.Extension{ca,cb,+sa,+sb,+fits,extends,joined} = env
  +aa = Blob.shape(old,a,ca)
  +bb = Blob.shape(len,b,cb)
  Num.num_prefix(s,e,old,a,len,b,tail,limit,aa,bb,fits,sa,sb,extends,D.joined_visible(old,a,len,b,tail,limit,aa,bb,sa,sb,fits,joined),start,end)

def same_line(+s: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    env: Blob.Extension<old,a,len,b,tail,limit>,+start: N.le(U32.to_nat(s),U32.to_nat(e)),end: N.lt(U32.to_nat(e),U32.to_nat(old))) ->
    Item.same_payload(s,U32.sub(e,s),old,a,len,b):
  +x = U32.to_nat(s)
  +y = U32.to_nat(e)
  +p = U32.to_nat(old)
  +w = U32.to_nat(U32.sub(e,s))
  Blob.same_slice(s,U32.sub(e,s),old,a,len,b,tail,limit,env,
    (%Equal.sym(Nat,w,Nat.sub(y,x),L.u32_sub_nat(e,s,start)) : N.le(Nat.add(x,_),p)
     %Equal.sym(Nat,Nat.add(x,Nat.sub(y,x)),y,N.add_sub_of_le(x,y,start)) : N.le(_,p)
     N.le_of_lt(y,p,end)))

def boolean_line(+s: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,-stack: List<&1,R.Frame>,
    +env: Blob.Extension<old,a,len,b,tail,limit>,start: N.le(U32.to_nat(s),U32.to_nat(e)),end: N.lt(U32.to_nat(e),U32.to_nat(old))) ->
    {D.replace_buffer(D.Buf(len,b),R.item(35,s,e,D.Buf(old,a),stack)) == R.item(35,s,e,D.Buf(len,b),stack) : Bytes.Bytes & R.St}:
  +inside = N.lt_of_le_of_lt(U32.to_nat(s),U32.to_nat(e),U32.to_nat(old),start,end)
  Item.boolean_prefix(old,a,len,b,s,U32.add(e,2),U32.is_eq(e,U32.add(s,1)),stack,inside,
    N.lt_of_lt_of_le(U32.to_nat(s),U32.to_nat(old),U32.to_nat(len),inside,Blob.increasing(old,a,len,b,tail,limit,env)),
    Blob.same_peek(s,old,a,len,b,tail,limit,env,inside))

def complete(kind: Line,+s: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,-stack: List<&1,R.Frame>,
    env: Blob.Extension<old,a,len,b,tail,limit>,start: N.le(U32.to_nat(s),U32.to_nat(e)),end: N.lt(U32.to_nat(e),U32.to_nat(old))) ->
    {D.replace_buffer(D.Buf(len,b),R.item(tag(kind),s,e,D.Buf(old,a),stack)) ==
      R.item(tag(kind),s,e,D.Buf(len,b),stack) : Bytes.Bytes & R.St}:
  match kind:
    case SimpleLine{}:
      Item.line_prefix(0,old,a,len,b,s,U32.sub(e,s),U32.add(e,2),stack,same_line(s,e,old,a,len,b,tail,limit,env,start,end))
    case ErrorLine{}:
      Item.line_prefix(1,old,a,len,b,s,U32.sub(e,s),U32.add(e,2),stack,same_line(s,e,old,a,len,b,tail,limit,env,start,end))
    case DoubleLine{}:
      Item.line_prefix(2,old,a,len,b,s,U32.sub(e,s),U32.add(e,2),stack,same_line(s,e,old,a,len,b,tail,limit,env,start,end))
    case BigNumLine{}:
      Item.line_prefix(3,old,a,len,b,s,U32.sub(e,s),U32.add(e,2),stack,same_line(s,e,old,a,len,b,tail,limit,env,start,end))
    case IntegerLine{}:
      Item.int_prefix(old,a,len,b,s,e,U32.add(e,2),stack,same_num(s,e,old,a,len,b,tail,limit,env,start,end))
    case NullLine{}: {==}
    case BooleanLine{}: boolean_line(s,e,old,a,len,b,tail,limit,stack,env,start,end)
    case ArrayLine{}:
      Item.agg_prefix(0,old,a,len,b,s,e,U32.add(e,2),stack,same_num(s,e,old,a,len,b,tail,limit,env,start,end))
    case MapLine{}:
      Item.agg_prefix(1,old,a,len,b,s,e,U32.add(e,2),stack,same_num(s,e,old,a,len,b,tail,limit,env,start,end))
    case SetLine{}:
      Item.agg_prefix(2,old,a,len,b,s,e,U32.add(e,2),stack,same_num(s,e,old,a,len,b,tail,limit,env,start,end))
    case AttrLine{}:
      Item.agg_prefix(3,old,a,len,b,s,e,U32.add(e,2),stack,same_num(s,e,old,a,len,b,tail,limit,env,start,end))
    case PushLine{}:
      Item.agg_prefix(4,old,a,len,b,s,e,U32.add(e,2),stack,same_num(s,e,old,a,len,b,tail,limit,env,start,end))

def header_found(+kind: Line,+pos: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    -stack: List<&1,R.Frame>,+env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit),
    +found: {Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",U32.add(pos,1))) == Some{U32.to_nat(e)} : Maybe<&2,Nat>},
    bounds: N.le(2n,String.length(Bytes.to_string(D.Buf(old,a)))) &
      N.le(U32.to_nat(U32.add(pos,1)),Nat.sub(String.length(Bytes.to_string(D.Buf(old,a))),2n)) &
      N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(e)) &
      N.le(Nat.add(U32.to_nat(e),2n),String.length(Bytes.to_string(D.Buf(old,a))))) ->
    {D.replace_buffer(D.Buf(len,b),R.head.eol(tag(kind),pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",U32.add(pos,1)))) ==
      R.head.eol(tag(kind),pos,stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.add(pos,1))) : Bytes.Bytes & R.St}:
  Blob.Extension{+ca,+cb,+sa,+sb,+fits,extends,+joined} = env
  (fit,range,start,within) = bounds
  +aa = Blob.shape(old,a,ca)
  +bb = Blob.shape(len,b,cb)
  +s = U32.add(pos,1)
  +u = U32.to_nat(e)
  +p = Bytes.to_string(D.Buf(old,a))
  +k = tag(kind)
  +end : N.lt(u,U32.to_nat(old)) = (
    %D.linked_length(old,a,limit,aa,sa,fits) : N.lt(u,_)
    N.lt_of_lt_of_le(u,Nat.add(u,2n),String.length(p),N.lt_add_of_pos_right(u,1n),within))
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(old,a),"\r\n",s),(D.Buf(old,a),Some{e}),D.reify_find(old,a,"\r\n",s,e,found)) :
    {D.replace_buffer(D.Buf(len,b),R.head.eol(k,pos,stack,_)) == R.head.eol(k,pos,stack,Bytes.find.from(D.Buf(len,b),"\r\n",s)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(len,b),"\r\n",s),(D.Buf(len,b),Some{e}),
    D.keep_delimiter(s,e,old,a,len,b,tail,limit,aa,bb,sa,sb,fits,width,joined,fit,range,found)) :
    {D.replace_buffer(D.Buf(len,b),R.item(k,s,e,D.Buf(old,a),stack)) == R.head.eol(k,pos,stack,_) : Bytes.Bytes & R.St}
  complete(kind,s,e,old,a,len,b,tail,limit,stack,Blob.Extension{ca,cb,sa,sb,fits,extends,joined},start,end)

def header_complete(+kind: Line,+pos: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    -stack: List<&1,R.Frame>,+env: Blob.Extension<old,a,len,b,tail,limit>,+width: N.lt(2n,limit),
    +found: {Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",U32.add(pos,1))) == Some{U32.to_nat(e)} : Maybe<&2,Nat>}) ->
    {D.replace_buffer(D.Buf(len,b),R.head.eol(tag(kind),pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",U32.add(pos,1)))) ==
      R.head.eol(tag(kind),pos,stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.add(pos,1))) : Bytes.Bytes & R.St}:
  Blob.Extension{+ca,cb,+sa,sb,+fits,extends,joined} = env
  +s = U32.add(pos,1)
  +p = Bytes.to_string(D.Buf(old,a))
  +available : {Search.seek(p,"\r\n",U32.to_nat(s)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>} = (
    %Search.seek_linked_tree(old,a,"\r\n",s,Blob.shape(old,a,ca),limit,sa,fits,width) : {_ == Some{U32.to_nat(e)} : Maybe<&2,Nat>}
    found)
  header_found(kind,pos,e,old,a,len,b,tail,limit,stack,Blob.Extension{ca,cb,sa,sb,fits,extends,joined},width,found,
    D.seek_bounds("\r\n",p,U32.to_nat(s),U32.to_nat(e),available))
