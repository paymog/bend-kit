import Base
import ./pure.bend as R
import ./driver-rebase-proof.bend as Driver
import ./delimiter-proof.bend as D
import ./numeric-prefix-proof.bend as Num
import ./item-prefix-proof.bend as Item
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N
import ./rebase-byte-proof.bend as Byte
import ./blob-rebase-proof.bend as Compact
import ./blob-prefix-proof.bend as Blob
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./payload-prefix-proof.bend as Payload
import ./line-prefix-proof.bend as Line
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def text(+tag: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +s: U32,+e: U32,+i: U32,+j: U32,+x: U32,+y: U32,+cut: U32,-stack: List<&1,R.Frame>,
    at: {U32.sub(x,cut) == y : U32},
    same: {Bytes.snd(Bytes.slice(D.Buf(old,a),s,U32.sub(e,s))) == Bytes.snd(Bytes.slice(D.Buf(len,b),i,U32.sub(j,i))) : Bytes.Bytes}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.line.st(tag,x,stack,Bytes.slice(D.Buf(old,a),s,U32.sub(e,s))),cut) ==
      R.line.st(tag,y,stack,Bytes.slice(D.Buf(len,b),i,U32.sub(j,i))) : Bytes.Bytes & R.St}:
  +m = U32.sub(e,s)
  +n = U32.sub(j,i)
  -p = Bytes.snd(Bytes.slice(D.Buf(old,a),s,m))
  -q = Bytes.snd(Bytes.slice(D.Buf(len,b),i,n))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(old,a),s,m),(D.Buf(old,a),p),Payload.slice_pair(s,m,old,a)) :
    {Driver.buffer_shift(D.Buf(len,b),R.line.st(tag,x,stack,_),cut) == R.line.st(tag,y,stack,Bytes.slice(D.Buf(len,b),i,n)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,b),i,n),(D.Buf(len,b),q),Payload.slice_pair(i,n,len,b)) :
    {(D.Buf(len,b),R.SDone{R.line.val(tag,p),U32.sub(x,cut),stack}) == R.line.st(tag,y,stack,_) : Bytes.Bytes & R.St}
  %at : {(D.Buf(len,b),R.SDone{R.line.val(tag,p),U32.sub(x,cut),stack}) == (D.Buf(len,b),R.SDone{R.line.val(tag,q),_,stack}) : Bytes.Bytes & R.St}
  Equal.cong(Bytes.Bytes,Bytes.Bytes & R.St,d => (D.Buf(len,b),R.SDone{R.line.val(tag,d),U32.sub(x,cut),stack}),p,q,same)

def null(ok: Bool,+i: U32,+cut: U32,-stack: List<&1,R.Frame>) ->
    {Driver.shifted(R.null.st(ok,i,stack),cut) == R.null.st(ok,U32.sub(i,cut),stack) : R.St}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def int_value(m: Maybe<&1,R.Val>,+i: U32,+cut: U32,-stack: List<&1,R.Frame>) ->
    {Driver.shifted(R.int.done(m,i,stack),cut) == R.int.done(m,U32.sub(i,cut),stack) : R.St}:
  match m:
    case None{}: {==}
    case Some{v}: {==}

def aggregate_open(empty: Bool,+kind: U32,+left: U32,+i: U32,+cut: U32,-stack: List<&1,R.Frame>) ->
    {Driver.shifted(R.agg.open(empty,kind,left,i,stack),cut) == R.agg.open(empty,kind,left,U32.sub(i,cut),stack) : R.St}:
  match empty:
    case False{}: {==}
    case True{}: {==}

def aggregate_bad(bad: Bool,+kind: U32,+n: U32,+i: U32,+cut: U32,-stack: List<&1,R.Frame>) ->
    {Driver.shifted(R.agg.bad(bad,kind,n,i,stack),cut) == R.agg.bad(bad,kind,n,U32.sub(i,cut),stack) : R.St}:
  match bad:
    case True{}: {==}
    case False{}: aggregate_open(U32.is_eq(R.agg.left(kind,n),0),kind,R.agg.left(kind,n),i,cut,stack)

def aggregate_nil(nil: Bool,+kind: U32,+n: U32,+i: U32,+cut: U32,-stack: List<&1,R.Frame>) ->
    {Driver.shifted(R.agg.nil(nil,kind,n,i,stack),cut) == R.agg.nil(nil,kind,n,U32.sub(i,cut),stack) : R.St}:
  match nil:
    case True{}: null(U32.is_eq(kind,0),i,cut,stack)
    case False{}: aggregate_bad(U32.is_eq(n,4294967294),kind,n,i,cut,stack)

def boolean(ok: Bool,+v: Bool,+i: U32,+cut: U32,-stack: List<&1,R.Frame>) ->
    {Driver.shifted(R.boolean.done(ok,v,i,stack),cut) == R.boolean.done(ok,v,U32.sub(i,cut),stack) : R.St}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def numeric_apply(agg: Bool,+k: U32,+p: U32,stack: List<&1,R.Frame>,r: Bytes.Bytes & R.Num) -> Bytes.Bytes & R.St:
  match agg:
    case False{}: R.int.st(p,stack,r)
    case True{}: R.agg.st(k,p,stack,r)

def numeric_state(agg: Bool,+k: U32,+p: U32,+cut: U32,-stack: List<&1,R.Frame>,num: R.Num,
    -old: Bytes.Bytes,-new: Bytes.Bytes) ->
    {Driver.buffer_shift(new,numeric_apply(agg,k,p,stack,(old,num)),cut) ==
      numeric_apply(agg,k,U32.sub(p,cut),stack,(new,num)) : Bytes.Bytes & R.St}:
  match agg:
    case False{}:
      m = R.int.of(num)
      Equal.cong(R.St,Bytes.Bytes & R.St,s => (new,s),Driver.shifted(R.int.done(m,p,stack),cut),
        R.int.done(m,U32.sub(p,cut),stack),int_value(m,p,cut,stack))
    case True{}:
      +n = R.len.of(num)
      +nil = U32.is_eq(n,4294967295)
      Equal.cong(R.St,Bytes.Bytes & R.St,s => (new,s),Driver.shifted(R.agg.nil(nil,k,n,p,stack),cut),
        R.agg.nil(nil,k,n,U32.sub(p,cut),stack),aggregate_nil(nil,k,n,p,cut,stack))

def numeric(+agg: Bool,+k: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +s: U32,+e: U32,+i: U32,+j: U32,+x: U32,+y: U32,+cut: U32,-stack: List<&1,R.Frame>,
    at: {U32.sub(x,cut) == y : U32},same: {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),i,j)) : R.Num}) ->
    {Driver.buffer_shift(D.Buf(len,b),numeric_apply(agg,k,x,stack,R.num(D.Buf(old,a),s,e)),cut) ==
      numeric_apply(agg,k,y,stack,R.num(D.Buf(len,b),i,j)) : Bytes.Bytes & R.St}:
  +u = Num.take_num(R.num(D.Buf(old,a),s,e))
  +v = Num.take_num(R.num(D.Buf(len,b),i,j))
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(old,a),s,e),(D.Buf(old,a),u),Num.num_pair(old,a,s,e)) :
    {Driver.buffer_shift(D.Buf(len,b),numeric_apply(agg,k,x,stack,_),cut) ==
      numeric_apply(agg,k,y,stack,R.num(D.Buf(len,b),i,j)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,b),i,j),(D.Buf(len,b),v),Num.num_pair(len,b,i,j)) :
    {Driver.buffer_shift(D.Buf(len,b),numeric_apply(agg,k,x,stack,(D.Buf(old,a),u)),cut) ==
      numeric_apply(agg,k,y,stack,_) : Bytes.Bytes & R.St}
  %at : {Driver.buffer_shift(D.Buf(len,b),numeric_apply(agg,k,x,stack,(D.Buf(old,a),u)),cut) ==
    numeric_apply(agg,k,_,stack,(D.Buf(len,b),v)) : Bytes.Bytes & R.St}
  %same : {Driver.buffer_shift(D.Buf(len,b),numeric_apply(agg,k,x,stack,(D.Buf(old,a),u)),cut) ==
    numeric_apply(agg,k,U32.sub(x,cut),stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  numeric_state(agg,k,x,cut,stack,u,D.Buf(old,a),D.Buf(len,b))

def boolean_item(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +s: U32,+i: U32,+x: U32,+y: U32,+cut: U32,+p: Bool,+q: Bool,-stack: List<&1,R.Frame>,
    at: {U32.sub(x,cut) == y : U32},one: {p == q : Bool},
    ia: N.lt(U32.to_nat(s),U32.to_nat(old)),ib: N.lt(U32.to_nat(i),U32.to_nat(len)),
    seen: {Packed.peek(a,s) == Packed.peek(b,i) : U32}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.boolean.st(x,stack,p,R.byte(D.Buf(old,a),s)),cut) ==
      R.boolean.st(y,stack,q,R.byte(D.Buf(len,b),i)) : Bytes.Bytes & R.St}:
  +u = Packed.peek(a,s)
  +v = Packed.peek(b,i)
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(old,a),s),(D.Buf(old,a),u),Item.byte_pair(old,a,s,ia)) :
    {Driver.buffer_shift(D.Buf(len,b),R.boolean.st(x,stack,p,_),cut) == R.boolean.st(y,stack,q,R.byte(D.Buf(len,b),i)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,b),i),(D.Buf(len,b),v),Item.byte_pair(len,b,i,ib)) :
    {Driver.buffer_shift(D.Buf(len,b),R.boolean.st(x,stack,p,(D.Buf(old,a),u)),cut) == R.boolean.st(y,stack,q,_) : Bytes.Bytes & R.St}
  %at : {Driver.buffer_shift(D.Buf(len,b),R.boolean.st(x,stack,p,(D.Buf(old,a),u)),cut) == R.boolean.st(_,stack,q,(D.Buf(len,b),v)) : Bytes.Bytes & R.St}
  %one : {Driver.buffer_shift(D.Buf(len,b),R.boolean.st(x,stack,p,(D.Buf(old,a),u)),cut) ==
    R.boolean.st(U32.sub(x,cut),stack,_,(D.Buf(len,b),v)) : Bytes.Bytes & R.St}
  %seen : {Driver.buffer_shift(D.Buf(len,b),R.boolean.st(x,stack,p,(D.Buf(old,a),u)),cut) ==
    R.boolean.st(U32.sub(x,cut),stack,p,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  +ok = Bool.and(p,Bool.or(U32.is_eq(u,116),U32.is_eq(u,102)))
  +value = U32.is_eq(u,116)
  Equal.cong(R.St,Bytes.Bytes & R.St,t => (D.Buf(len,b),t),
    Driver.shifted(R.boolean.done(ok,value,x,stack),cut),R.boolean.done(ok,value,U32.sub(x,cut),stack),boolean(ok,value,x,cut,stack))

type Span<-s: U32,-e: U32,-i: U32,-j: U32,-old: U32,-len: U32,-cut: U32> is Data:
  Span{first: {U32.to_nat(s) == Nat.add(U32.to_nat(cut),U32.to_nat(i)) : Nat},
    last: {U32.to_nat(e) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    oa: N.le(U32.to_nat(s),U32.to_nat(e)),ob: N.le(U32.to_nat(i),U32.to_nat(j)),
    ra: N.le(Nat.add(U32.to_nat(e),2n),U32.to_nat(old)),rb: N.le(Nat.add(U32.to_nat(j),2n),U32.to_nat(len))}

def line_before(+p: U32,+len: U32,room: N.le(Nat.add(U32.to_nat(p),2n),U32.to_nat(len))) ->
    N.lt(U32.to_nat(p),U32.to_nat(len)):
  +n = U32.to_nat(p)
  +m = U32.to_nat(len)
  +step : N.le(1n+n,Nat.add(n,2n)) = (
    %Equal.sym(Nat,Nat.add(n,2n),1n+Nat.add(n,1n),N.add_succ(n,1n)) : N.le(1n+n,_)
    N.succ_le_succ(n,Nat.add(n,1n),N.le_add_right(n,1n)))
  N.lt_of_succ_le(n,m,N.le_trans(1n+n,Nat.add(n,2n),m,step,room))

def line_after(+e: U32,+j: U32,+old: U32,+len: U32,+cut: U32,
    last: {U32.to_nat(e) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    ra: N.le(Nat.add(U32.to_nat(e),2n),U32.to_nat(old)),rb: N.le(Nat.add(U32.to_nat(j),2n),U32.to_nat(len))) ->
    {U32.sub(U32.add(e,2),cut) == U32.add(j,2) : U32}:
  Byte.word_offset(U32.add(e,2),U32.add(j,2),cut,
    Compact.advance(e,j,2,old,len,U32.to_nat(cut),last,
      Compact.literal_room(e,2,2n,old,{==},ra),Compact.literal_room(j,2,2n,len,{==},rb)))

def same_num(+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,env: Compact.Compacted<old,a,len,b,prior,limit>,
    +offset: {U32.to_nat(cut) == String.length(prior) : Nat},span: Span<s,e,i,j,old,len,cut>) ->
    {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),i,j)) : R.Num}:
  Compact.Compacted{ca,cb,sa,sb,fits,content} = env
  Span{first,last,oa,ob,ra,rb} = span
  +p : {U32.to_nat(s) == Nat.add(String.length(prior),U32.to_nat(i)) : Nat} = (
    %offset : {U32.to_nat(s) == Nat.add(_,U32.to_nat(i)) : Nat}
    first)
  +q : {U32.to_nat(e) == Nat.add(String.length(prior),U32.to_nat(j)) : Nat} = (
    %offset : {U32.to_nat(e) == Nat.add(_,U32.to_nat(j)) : Nat}
    last)
  Byte.number(s,e,i,j,prior,old,a,len,b,limit,Blob.shape(old,a,ca),Blob.shape(len,b,cb),sa,sb,fits,content,p,q,oa,ob,
    line_before(e,old,ra),line_before(j,len,rb))

def same_text(+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,env: Compact.Compacted<old,a,len,b,prior,limit>,
    offset: {U32.to_nat(cut) == String.length(prior) : Nat},span: Span<s,e,i,j,old,len,cut>) ->
    {Bytes.snd(Bytes.slice(D.Buf(old,a),s,U32.sub(e,s))) == Bytes.snd(Bytes.slice(D.Buf(len,b),i,U32.sub(j,i))) : Bytes.Bytes}:
  Span{+first,last,oa,+ob,ra,rb} = span
  +m = U32.sub(e,s)
  +n = U32.sub(j,i)
  +u = U32.to_nat(i)
  +v = U32.to_nat(n)
  +z = U32.to_nat(len)
  +width = Byte.same_width(U32.to_nat(cut),s,e,i,j,first,last,oa,ob)
  +room : N.le(Nat.add(u,v),z) = (
    %N.add_comm(v,u) : N.le(_,z)
    Byte.span_room(i,j,len,ob,N.le_of_lt(U32.to_nat(j),z,line_before(j,len,rb))))
  %Equal.sym(U32,m,n,width) :
    {Bytes.snd(Bytes.slice(D.Buf(old,a),s,_)) == Bytes.snd(Bytes.slice(D.Buf(len,b),i,n)) : Bytes.Bytes}
  Compact.slice(s,i,n,old,a,len,b,prior,limit,cut,env,offset,first,room)

def null_item(+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,-stack: List<&1,R.Frame>,at: {U32.sub(U32.add(e,2),cut) == U32.add(j,2) : U32},
    span: Span<s,e,i,j,old,len,cut>) ->
    {Driver.buffer_shift(D.Buf(len,b),R.item(95,s,e,D.Buf(old,a),stack),cut) ==
      R.item(95,i,j,D.Buf(len,b),stack) : Bytes.Bytes & R.St}:
  Span{first,last,oa,ob,ra,rb} = span
  +x = U32.add(e,2)
  +y = U32.add(j,2)
  +p = U32.is_eq(s,e)
  +q = U32.is_eq(i,j)
  %at : {(D.Buf(len,b),Driver.shifted(R.null.st(p,x,stack),cut)) ==
    (D.Buf(len,b),R.null.st(q,_,stack)) : Bytes.Bytes & R.St}
  %Byte.same_eq(U32.to_nat(cut),s,e,i,j,first,last) :
    {(D.Buf(len,b),Driver.shifted(R.null.st(p,x,stack),cut)) ==
      (D.Buf(len,b),R.null.st(_,U32.sub(x,cut),stack)) : Bytes.Bytes & R.St}
  Equal.cong(R.St,Bytes.Bytes & R.St,t => (D.Buf(len,b),t),Driver.shifted(R.null.st(p,x,stack),cut),
    R.null.st(p,U32.sub(x,cut),stack),null(p,x,cut,stack))

def one_room(+p: U32,+len: U32,inside: N.lt(U32.to_nat(p),U32.to_nat(len))) ->
    N.le(Nat.add(U32.to_nat(p),U32.to_nat(1)),U32.to_nat(len)):
  +n = U32.to_nat(p)
  +m = U32.to_nat(len)
  Compact.literal_room(p,1,1n,len,{==},
    %Equal.sym(Nat,Nat.add(n,1n),1n+Nat.add(n,0n),N.add_succ(n,0n)) : N.le(_,m)
    %Equal.sym(Nat,Nat.add(n,0n),n,N.add_zero(n)) : N.le(1n+_,m)
    N.succ_le_of_lt(n,m,inside))

def booleans(+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,
    env: Compact.Compacted<old,a,len,b,prior,limit>,offset: {U32.to_nat(cut) == String.length(prior) : Nat},
    at: {U32.sub(U32.add(e,2),cut) == U32.add(j,2) : U32},span: Span<s,e,i,j,old,len,cut>) ->
    {Driver.buffer_shift(D.Buf(len,b),R.item(35,s,e,D.Buf(old,a),stack),cut) ==
      R.item(35,i,j,D.Buf(len,b),stack) : Bytes.Bytes & R.St}:
  Compact.Compacted{ca,cb,sa,sb,fits,content} = env
  Span{+first,last,oa,ob,ra,rb} = span
  +x = U32.to_nat(s)
  +y = U32.to_nat(i)
  +m = U32.to_nat(old)
  +n = U32.to_nat(len)
  +k = U32.to_nat(cut)
  +ia = N.lt_of_le_of_lt(x,U32.to_nat(e),m,oa,line_before(e,old,ra))
  +ib = N.lt_of_le_of_lt(y,U32.to_nat(j),n,ob,line_before(j,len,rb))
  +first_off : {x == Nat.add(String.length(prior),y) : Nat} = (%offset : {x == Nat.add(_,y) : Nat}; first)
  +da = one_room(s,old,ia)
  +db = one_room(i,len,ib)
  +one = Byte.same_eq(k,e,U32.add(s,1),j,U32.add(i,1),last,Compact.advance(s,i,1,old,len,k,first,da,db))
  boolean_item(old,a,len,b,s,i,U32.add(e,2),U32.add(j,2),cut,U32.is_eq(e,U32.add(s,1)),U32.is_eq(j,U32.add(i,1)),stack,at,one,ia,ib,
    Byte.aligned(s,i,prior,old,a,len,b,limit,Blob.shape(old,a,ca),Blob.shape(len,b,cb),sa,sb,fits,content,first_off,ia,ib))

def complete_at(kind: Line.Line,+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,
    env: Compact.Compacted<old,a,len,b,prior,limit>,offset: {U32.to_nat(cut) == String.length(prior) : Nat},
    at: {U32.sub(U32.add(e,2),cut) == U32.add(j,2) : U32},span: Span<s,e,i,j,old,len,cut>) ->
    {Driver.buffer_shift(D.Buf(len,b),R.item(Line.tag(kind),s,e,D.Buf(old,a),stack),cut) ==
      R.item(Line.tag(kind),i,j,D.Buf(len,b),stack) : Bytes.Bytes & R.St}:
  match kind:
    case Line.SimpleLine{}:
      text(0,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_text(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))
    case Line.ErrorLine{}:
      text(1,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_text(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))
    case Line.DoubleLine{}:
      text(2,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_text(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))
    case Line.BigNumLine{}:
      text(3,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_text(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))
    case Line.IntegerLine{}:
      numeric(False{},0,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_num(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))
    case Line.NullLine{}:
      null_item(s,e,i,j,old,a,len,b,cut,stack,at,span)
    case Line.BooleanLine{}:
      booleans(s,e,i,j,old,a,len,b,cut,prior,limit,stack,env,offset,at,span)
    case Line.ArrayLine{}:
      numeric(True{},0,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_num(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))
    case Line.MapLine{}:
      numeric(True{},1,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_num(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))
    case Line.SetLine{}:
      numeric(True{},2,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_num(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))
    case Line.AttrLine{}:
      numeric(True{},3,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_num(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))
    case Line.PushLine{}:
      numeric(True{},4,old,a,len,b,s,e,i,j,U32.add(e,2),U32.add(j,2),cut,stack,at,same_num(s,e,i,j,old,a,len,b,cut,prior,limit,env,offset,span))

def complete(+kind: Line.Line,+s: U32,+e: U32,+i: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,
    env: Compact.Compacted<old,a,len,b,prior,limit>,offset: {U32.to_nat(cut) == String.length(prior) : Nat},
    span: Span<s,e,i,j,old,len,cut>) ->
    {Driver.buffer_shift(D.Buf(len,b),R.item(Line.tag(kind),s,e,D.Buf(old,a),stack),cut) ==
      R.item(Line.tag(kind),i,j,D.Buf(len,b),stack) : Bytes.Bytes & R.St}:
  Span{first,+last,oa,ob,+ra,+rb} = span
  complete_at(kind,s,e,i,j,old,a,len,b,cut,prior,limit,stack,env,offset,line_after(e,j,old,len,cut,last,ra,rb),Span{first,last,oa,ob,ra,rb})
