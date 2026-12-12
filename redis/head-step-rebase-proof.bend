import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./header-dispatch-proof.bend as Tag
import ./driver-rebase-proof.bend as Driver
import ./blob-rebase-proof.bend as Compact
import ./rebase-byte-proof.bend as Byte
import ./rebase-search-proof.bend as Search
import ./item-prefix-proof.bend as Item
import ./line-rebase-proof.bend as Line
import ./blob-prefix-proof.bend as Blob
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def missing(end: Bool,+i: U32,+cut: U32,-stack: List<&1,R.Frame>) ->
    {Driver.shifted(R.head.missing(end,i,stack),cut) == R.head.missing(end,U32.sub(i,cut),stack) : R.St}:
  match end:
    case False{}: {==}
    case True{}: {==}

def head_known(ok: Bool,+t: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Compact.Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},+in_pos: N.le(U32.to_nat(cut),U32.to_nat(i)),
    width: N.lt(2n,limit),+ia: N.lt(U32.to_nat(i),U32.to_nat(old)),+ib: N.lt(U32.to_nat(U32.sub(i,cut)),U32.to_nat(len)),
    known: {R.known(t) == ok : Bool}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.known(ok,t,i,stack,D.Buf(old,a)),cut) ==
      R.head.known(ok,t,U32.sub(i,cut),stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match ok:
    case False{}:
      +j = U32.sub(i,cut)
      +e = U32.is_eq(t,256)
      %Equal.sym(R.St,Driver.shifted(R.head.missing(e,i,stack),cut),R.head.missing(e,j,stack),missing(e,i,cut,stack)) :
        {(D.Buf(len,b),_) == (D.Buf(len,b),R.head.missing(e,j,stack)) : Bytes.Bytes & R.St}
      {==}
    case True{}:
      +j = U32.sub(i,cut)
      +x = U32.add(i,1)
      +y = U32.add(j,1)
      +k = U32.to_nat(cut)
      +aligned = Equal.sym(Nat,Nat.add(k,U32.to_nat(j)),U32.to_nat(i),Search.offset_sum(i,cut,k,{==},in_pos))
      +after = Compact.advance(i,j,1,old,len,k,aligned,Line.one_room(i,old,ia),Line.one_room(j,len,ib))
      +in_scan : N.le(k,U32.to_nat(x)) =
        (%Equal.sym(Nat,U32.to_nat(x),Nat.add(k,U32.to_nat(y)),after) : N.le(k,_); N.le_add_right(k,U32.to_nat(y)))
      +at = Byte.word_offset(x,y,cut,after)
      +ob : N.le(U32.to_nat(y),U32.to_nat(U32.sub(x,cut))) =
        (%Equal.sym(U32,U32.sub(x,cut),y,at) : N.le(U32.to_nat(y),U32.to_nat(_)); N.le_refl(U32.to_nat(y)))
      +proof :
        {Driver.buffer_shift(D.Buf(len,b),R.head.eol(t,i,stack,Bytes.find.from(D.Buf(old,a),"\r\n",x)),cut) ==
          R.head.eol(t,j,stack,Bytes.find.from(D.Buf(len,b),"\r\n",y)) : Bytes.Bytes & R.St} = (
        %at :
          {Driver.buffer_shift(D.Buf(len,b),R.head.eol(t,i,stack,Bytes.find.from(D.Buf(old,a),"\r\n",x)),cut) ==
            R.head.eol(t,j,stack,Bytes.find.from(D.Buf(len,b),"\r\n",_)) : Bytes.Bytes & R.St}
        Tag.known_header(t,Tag.view(t),i,x,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,N.le_refl(U32.to_nat(x)),ob,known))
      proof

def observed(+t: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Compact.Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},in_pos: N.le(U32.to_nat(cut),U32.to_nat(i)),
    width: N.lt(2n,limit),+ia: N.lt(U32.to_nat(i),U32.to_nat(old)),+ib: N.lt(U32.to_nat(U32.sub(i,cut)),U32.to_nat(len)),
    ea: {Packed.peek(a,i) == t : U32},eb: {Packed.peek(b,U32.sub(i,cut)) == t : U32}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,R.byte(D.Buf(old,a),i)),cut) ==
      R.head(U32.sub(i,cut),stack,R.byte(D.Buf(len,b),U32.sub(i,cut))) : Bytes.Bytes & R.St}:
  +j = U32.sub(i,cut)
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(old,a),i),(D.Buf(old,a),Packed.peek(a,i)),Item.byte_pair(old,a,i,ia)) :
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,_),cut) == R.head(j,stack,R.byte(D.Buf(len,b),j)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,b),j),(D.Buf(len,b),Packed.peek(b,j)),Item.byte_pair(len,b,j,ib)) :
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,(D.Buf(old,a),Packed.peek(a,i))),cut) == R.head(j,stack,_) : Bytes.Bytes & R.St}
  %Equal.sym(U32,Packed.peek(a,i),t,ea) :
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,(D.Buf(old,a),_)),cut) == R.head(j,stack,(D.Buf(len,b),Packed.peek(b,j))) : Bytes.Bytes & R.St}
  %Equal.sym(U32,Packed.peek(b,j),t,eb) :
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,(D.Buf(old,a),t)),cut) == R.head(j,stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  head_known(R.known(t),t,i,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,width,ia,ib,{==})

def outside_byte(+i: U32,+len: U32,+a: Tree.Tree<U32>,outside: N.le(U32.to_nat(len),U32.to_nat(i))) ->
    {R.byte(D.Buf(len,a),i) == (D.Buf(len,a),256) : Bytes.Bytes & U32}:
  +op = U32.is_lt(i,len)
  +no = Equal.trans(Bool,op,Nat.is_lt(U32.to_nat(i),U32.to_nat(len)),False{},L.u32_is_lt_nat(i,len),
    N.not_lt_of_le(U32.to_nat(len),U32.to_nat(i),outside))
  %Equal.sym(Bool,op,False{},no) :
    {R.byte.of(Bytes.get.if(_,len,Tree.reify(U32,a),i)) == (D.Buf(len,a),256) : Bytes.Bytes & U32}
  {==}

def outside_head(+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,-stack: List<&1,R.Frame>,
    oa: N.le(U32.to_nat(old),U32.to_nat(i)),ob: N.le(U32.to_nat(len),U32.to_nat(U32.sub(i,cut)))) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,R.byte(D.Buf(old,a),i)),cut) ==
      R.head(U32.sub(i,cut),stack,R.byte(D.Buf(len,b),U32.sub(i,cut))) : Bytes.Bytes & R.St}:
  +j = U32.sub(i,cut)
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(old,a),i),(D.Buf(old,a),256),outside_byte(i,old,a,oa)) :
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,_),cut) == R.head(j,stack,R.byte(D.Buf(len,b),j)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,b),j),(D.Buf(len,b),256),outside_byte(j,len,b,ob)) :
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,(D.Buf(old,a),256)),cut) == R.head(j,stack,_) : Bytes.Bytes & R.St}
  {==}

def inside_head(+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Compact.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},+in_pos: N.le(U32.to_nat(cut),U32.to_nat(i)),
    width: N.lt(2n,limit),+ia: N.lt(U32.to_nat(i),U32.to_nat(old)),+ib: N.lt(U32.to_nat(U32.sub(i,cut)),U32.to_nat(len))) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,R.byte(D.Buf(old,a),i)),cut) ==
      R.head(U32.sub(i,cut),stack,R.byte(D.Buf(len,b),U32.sub(i,cut))) : Bytes.Bytes & R.St}:
  Compact.Compacted{ca,cb,sa,sb,fits,content} = env
  +j = U32.sub(i,cut)
  +k = String.length(prior)
  +offset = Equal.sym(Nat,Nat.add(k,U32.to_nat(j)),U32.to_nat(i),Search.offset_sum(i,cut,k,prefix,in_pos))
  +same = Byte.aligned(i,j,prior,old,a,len,b,limit,Blob.shape(old,a,ca),Blob.shape(len,b,cb),sa,sb,fits,content,offset,ia,ib)
  observed(Packed.peek(b,j),i,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,width,ia,ib,same,{==})

def inside_shift(+i: U32,+j: U32,+old: U32,+len: U32,+k: Nat,
    at: {U32.to_nat(i) == Nat.add(k,U32.to_nat(j)) : Nat},
    length: {U32.to_nat(old) == Nat.add(k,U32.to_nat(len)) : Nat}) ->
    {Nat.is_lt(U32.to_nat(i),U32.to_nat(old)) == Nat.is_lt(U32.to_nat(j),U32.to_nat(len)) : Bool}:
  +x = U32.to_nat(j)
  +y = U32.to_nat(len)
  %Equal.sym(Nat,U32.to_nat(i),Nat.add(k,x),at) : {Nat.is_lt(_,U32.to_nat(old)) == Nat.is_lt(x,y) : Bool}
  %Equal.sym(Nat,U32.to_nat(old),Nat.add(k,y),length) : {Nat.is_lt(Nat.add(k,x),_) == Nat.is_lt(x,y) : Bool}
  Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(Nat.add(k,x),Nat.add(k,y)),Nat.cmp(x,y),Byte.cmp_shift(k,x,y))

def head_case(inside: Bool,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Compact.Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},in_pos: N.le(U32.to_nat(cut),U32.to_nat(i)),width: N.lt(2n,limit),
    ia: {Nat.is_lt(U32.to_nat(i),U32.to_nat(old)) == inside : Bool},
    ib: {Nat.is_lt(U32.to_nat(U32.sub(i,cut)),U32.to_nat(len)) == inside : Bool}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,R.byte(D.Buf(old,a),i)),cut) ==
      R.head(U32.sub(i,cut),stack,R.byte(D.Buf(len,b),U32.sub(i,cut))) : Bytes.Bytes & R.St}:
  match inside:
    case True{}: inside_head(i,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,width,ia,ib)
    case False{}:
      outside_head(i,old,a,len,b,cut,stack,N.le_of_not_lt(U32.to_nat(i),U32.to_nat(old),ia),
        N.le_of_not_lt(U32.to_nat(U32.sub(i,cut)),U32.to_nat(len),ib))

def head(+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Compact.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},+in_pos: N.le(U32.to_nat(cut),U32.to_nat(i)),width: N.lt(2n,limit)) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head(i,stack,R.byte(D.Buf(old,a),i)),cut) ==
      R.head(U32.sub(i,cut),stack,R.byte(D.Buf(len,b),U32.sub(i,cut))) : Bytes.Bytes & R.St}:
  Compact.Compacted{ca,cb,sa,sb,fits,content} = env
  +j = U32.sub(i,cut)
  +k = String.length(prior)
  +at = Equal.sym(Nat,Nat.add(k,U32.to_nat(j)),U32.to_nat(i),Search.offset_sum(i,cut,k,prefix,in_pos))
  +length = Byte.length_shift(prior,old,a,len,b,limit,Blob.shape(old,a,ca),Blob.shape(len,b,cb),sa,sb,fits,content)
  +same = inside_shift(i,j,old,len,k,at,length)
  head_case(Nat.is_lt(U32.to_nat(i),U32.to_nat(old)),i,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,width,
    {==},Equal.sym(Bool,Nat.is_lt(U32.to_nat(i),U32.to_nat(old)),Nat.is_lt(U32.to_nat(j),U32.to_nat(len)),same))
