import Base
import ./pure.bend as R
import ./driver-rebase-proof.bend as Driver
import ./line-rebase-proof.bend as Line
import ./blob-rebase-proof.bend as Compact
import ./rebase-byte-proof.bend as Byte
import ./rebase-search-proof.bend as Search
import ./delimiter-proof.bend as D
import ./blob-prefix-proof.bend as Blob
import ../lemmas/array.bend as Tree
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as PackedSearch
import ./line-prefix-proof.bend as Tag
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def pick_offset(ok: Bool,+k: Nat,+a: U32,+b: U32,+x: U32,+y: U32,
    first: {U32.to_nat(a) == Nat.add(k,U32.to_nat(x)) : Nat},last: {U32.to_nat(b) == Nat.add(k,U32.to_nat(y)) : Nat}) ->
    {U32.to_nat(Bool.pick(U32,ok,b,a)) == Nat.add(k,U32.to_nat(Bool.pick(U32,ok,y,x))) : Nat}:
  match ok:
    case False{}: first
    case True{}: last

def max_unfold(a: U32,b: U32) -> {U32.max(a,b) == Bool.pick(U32,U32.is_lt(a,b),b,a) : U32}:
  match a b:
    case U32{+x} U32{+y}: {==}

def max_offset(+k: Nat,+a: U32,+b: U32,+x: U32,+y: U32,
    +first: {U32.to_nat(a) == Nat.add(k,U32.to_nat(x)) : Nat},+last: {U32.to_nat(b) == Nat.add(k,U32.to_nat(y)) : Nat}) ->
    {U32.to_nat(U32.max(a,b)) == Nat.add(k,U32.to_nat(U32.max(x,y))) : Nat}:
  +t = U32.is_lt(a,b)
  %Equal.sym(U32,U32.max(a,b),Bool.pick(U32,t,b,a),max_unfold(a,b)) :
    {U32.to_nat(_) == Nat.add(k,U32.to_nat(U32.max(x,y))) : Nat}
  %Equal.sym(U32,U32.max(x,y),Bool.pick(U32,U32.is_lt(x,y),y,x),max_unfold(x,y)) :
    {U32.to_nat(Bool.pick(U32,t,b,a)) == Nat.add(k,U32.to_nat(_)) : Nat}
  %Byte.same_lt(k,a,b,x,y,first,last) :
    {U32.to_nat(Bool.pick(U32,t,b,a)) == Nat.add(k,U32.to_nat(Bool.pick(U32,_,y,x))) : Nat}
  pick_offset(t,k,a,b,x,y,first,last)

def pred_sum(n: Nat,+k: Nat,positive: N.le(1n,n)) ->
    {Nat.sub(Nat.add(k,n),1n) == Nat.add(k,Nat.sub(n,1n)) : Nat}:
  match n:
    case 0n: Empty.absurd({Nat.sub(Nat.add(k,0n),1n) == Nat.add(k,Nat.sub(0n,1n)) : Nat},N.lt_zero(0n,N.lt_of_succ_le(0n,0n,positive)))
    case 1n+ +p:
      +q = Nat.add(k,p)
      %Equal.sym(Nat,Nat.add(k,1n+p),1n+q,N.add_succ(k,p)) : {Nat.sub(_,1n) == Nat.add(k,Nat.sub(1n+p,1n)) : Nat}
      %Equal.sym(Nat,Nat.sub(q,0n),q,N.sub_zero(q)) : {_ == Nat.add(k,Nat.sub(p,0n)) : Nat}
      %Equal.sym(Nat,Nat.sub(p,0n),p,N.sub_zero(p)) : {q == Nat.add(k,_) : Nat}
      {==}

def prev_offset(+old: U32,+len: U32,+k: Nat,
    length: {U32.to_nat(old) == Nat.add(k,U32.to_nat(len)) : Nat},
    a: N.le(1n,U32.to_nat(old)),+b: N.le(1n,U32.to_nat(len))) ->
    {U32.to_nat(U32.sub(old,1)) == Nat.add(k,U32.to_nat(U32.sub(len,1))) : Nat}:
  +x = U32.to_nat(old)
  +y = U32.to_nat(len)
  +p = U32.to_nat(U32.sub(old,1))
  +q = U32.to_nat(U32.sub(len,1))
  +one : {U32.to_nat(1) == 1n : Nat} = {==}
  +la : N.le(U32.to_nat(1),x) = (%Equal.sym(Nat,U32.to_nat(1),1n,one) : N.le(_,x); a)
  +lb : N.le(U32.to_nat(1),y) = (%Equal.sym(Nat,U32.to_nat(1),1n,one) : N.le(_,y); b)
  +ea : {p == Nat.sub(x,1n) : Nat} = (%one : {p == Nat.sub(x,_) : Nat}; L.u32_sub_nat(old,1,la))
  +eb : {q == Nat.sub(y,1n) : Nat} = (%one : {q == Nat.sub(y,_) : Nat}; L.u32_sub_nat(len,1,lb))
  %Equal.sym(Nat,p,Nat.sub(x,1n),ea) : {_ == Nat.add(k,q) : Nat}
  %Equal.sym(Nat,q,Nat.sub(y,1n),eb) : {Nat.sub(x,1n) == Nat.add(k,_) : Nat}
  %Equal.sym(Nat,x,Nat.add(k,y),length) : {Nat.sub(_,1n) == Nat.add(k,Nat.sub(y,1n)) : Nat}
  pred_sum(y,k,b)

def wait(+kind: U32,+pos: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,-stack: List<&1,R.Frame>,
    +start: {U32.to_nat(pos) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    length: {U32.to_nat(old) == Nat.add(U32.to_nat(cut),U32.to_nat(len)) : Nat},
    +ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),+ib: N.lt(U32.to_nat(j),U32.to_nat(len))) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.wait(kind,pos,stack,(D.Buf(old,a),old)),cut) ==
      R.head.wait(kind,j,stack,(D.Buf(len,b),len)) : Bytes.Bytes & R.St}:
  +k = U32.to_nat(cut)
  +x = U32.to_nat(pos)
  +y = U32.to_nat(j)
  +al = N.le_trans(1n,1n+x,U32.to_nat(old),N.succ_le_succ(0n,x,N.zero_le(x)),N.succ_le_of_lt(x,U32.to_nat(old),ia))
  +bl = N.le_trans(1n,1n+y,U32.to_nat(len),N.succ_le_succ(0n,y,N.zero_le(y)),N.succ_le_of_lt(y,U32.to_nat(len),ib))
  +next = Compact.advance(pos,j,1,old,len,k,start,Line.one_room(pos,old,ia),Line.one_room(j,len,ib))
  +prior = prev_offset(old,len,k,length,al,bl)
  +u = U32.max(U32.add(pos,1),U32.sub(old,1))
  +v = U32.max(U32.add(j,1),U32.sub(len,1))
  %Equal.sym(U32,U32.sub(pos,cut),j,Byte.word_offset(pos,j,cut,start)) :
    {(D.Buf(len,b),R.SWait{R.SLine{kind,_,U32.sub(u,cut),stack}}) == (D.Buf(len,b),R.SWait{R.SLine{kind,j,v,stack}}) : Bytes.Bytes & R.St}
  %Equal.sym(U32,U32.sub(u,cut),v,
    Byte.word_offset(u,v,cut,max_offset(k,U32.add(pos,1),U32.sub(old,1),U32.add(j,1),U32.sub(len,1),next,prior))) :
    {(D.Buf(len,b),R.SWait{R.SLine{kind,j,_,stack}}) == (D.Buf(len,b),R.SWait{R.SLine{kind,j,v,stack}}) : Bytes.Bytes & R.St}
  {==}

def miss_result(+k: Nat,+x: Maybe<&2,Nat>,+y: Maybe<&2,Nat>,
    aligned: {x == Search.shift(k,y) : Maybe<&2,Nat>},missing: {y == None{} : Maybe<&2,Nat>}) ->
    {x == None{} : Maybe<&2,Nat>}:
  Equal.trans(Maybe<&2,Nat>,x,Search.shift(k,y),None{},aligned,
    Equal.cong(Maybe<&2,Nat>,Maybe<&2,Nat>,p => Search.shift(k,p),y,None{},missing))

def wait_from_pairs(+kind: U32,+pos: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,
    -stack: List<&1,R.Frame>,-x: Bytes.Bytes & Maybe<&2,U32>,-y: Bytes.Bytes & Maybe<&2,U32>,
    ex: {x == (D.Buf(old,a),None{}) : Bytes.Bytes & Maybe<&2,U32>},
    ey: {y == (D.Buf(len,b),None{}) : Bytes.Bytes & Maybe<&2,U32>},
    start: {U32.to_nat(pos) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    length: {U32.to_nat(old) == Nat.add(U32.to_nat(cut),U32.to_nat(len)) : Nat},
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(j),U32.to_nat(len))) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(kind,pos,stack,x),cut) ==
      R.head.eol(kind,j,stack,y) : Bytes.Bytes & R.St}:
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,x,(D.Buf(old,a),None{}),ex) :
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(kind,pos,stack,_),cut) == R.head.eol(kind,j,stack,y) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,y,(D.Buf(len,b),None{}),ey) :
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(kind,pos,stack,(D.Buf(old,a),None{})),cut) ==
      R.head.eol(kind,j,stack,_) : Bytes.Bytes & R.St}
  wait(kind,pos,j,old,a,len,b,cut,stack,start,length,ia,ib)

def miss(+kind: U32,+pos: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Compact.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},in_pos: N.le(U32.to_nat(cut),U32.to_nat(pos)),
    in_scan: N.le(U32.to_nat(cut),U32.to_nat(scan)),width: N.lt(2n,limit),
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(U32.sub(pos,cut)),U32.to_nat(len)),
    +missing: {PackedSearch.result(Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) == None{} : Maybe<&2,Nat>}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(kind,pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
      R.head.eol(kind,U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}:
  Compact.Compacted{ca,cb,+sa,+sb,+fits,+content} = env
  +c1 = Blob.shape(old,a,ca)
  +c2 = Blob.shape(len,b,cb)
  +j = U32.sub(pos,cut)
  +s = U32.sub(scan,cut)
  +k = U32.to_nat(cut)
  +y = PackedSearch.result(Bytes.find.from(D.Buf(len,b),"\r\n",s))
  +x = PackedSearch.result(Bytes.find.from(D.Buf(old,a),"\r\n",scan))
  +aligned = Search.compacted(scan,cut,prior,old,a,len,b,limit,c1,c2,sa,sb,fits,width,content,prefix,in_scan)
  +old_miss = miss_result(String.length(prior),x,y,aligned,missing)
  +position = Equal.sym(Nat,Nat.add(k,U32.to_nat(j)),U32.to_nat(pos),Search.offset_sum(pos,cut,k,{==},in_pos))
  +length : {U32.to_nat(old) == Nat.add(k,U32.to_nat(len)) : Nat} = (
    %Equal.sym(Nat,k,String.length(prior),prefix) : {U32.to_nat(old) == Nat.add(_,U32.to_nat(len)) : Nat}
    Byte.length_shift(prior,old,a,len,b,limit,c1,c2,sa,sb,fits,content))
  wait_from_pairs(kind,pos,j,old,a,len,b,cut,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan),Bytes.find.from(D.Buf(len,b),"\r\n",s),
    D.reify_result(old,a,"\r\n",scan,None{},old_miss),D.reify_result(len,b,"\r\n",s,None{},missing),position,length,ia,ib)

def clip(+s: String,+scan: U32,+e: U32,+len: U32,
    +length: {String.length(s) == U32.to_nat(len) : Nat},
    bounds: N.le(2n,String.length(s)) & N.le(U32.to_nat(scan),Nat.sub(String.length(s),2n)) &
      N.le(U32.to_nat(scan),U32.to_nat(e)) & N.le(Nat.add(U32.to_nat(e),2n),String.length(s))) ->
    N.le(U32.to_nat(scan),U32.to_nat(e)) & N.le(Nat.add(U32.to_nat(e),2n),U32.to_nat(len)):
  (min,after,begin,end) = bounds
  (begin,(%length : N.le(Nat.add(U32.to_nat(e),2n),_); end))

def seek_room(+scan: U32,+e: U32,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,
    +canon: D.Shape(len,a),+size: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),width: N.lt(2n,limit),
    found: {PackedSearch.result(Bytes.find.from(D.Buf(len,a),"\r\n",scan)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>}) ->
    N.le(U32.to_nat(scan),U32.to_nat(e)) & N.le(Nat.add(U32.to_nat(e),2n),U32.to_nat(len)):
  +s = Bytes.to_string(D.Buf(len,a))
  +seen : {PackedSearch.seek(s,"\r\n",U32.to_nat(scan)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>} = (
    %PackedSearch.seek_linked_tree(len,a,"\r\n",scan,canon,limit,size,fits,width) : {_ == Some{U32.to_nat(e)} : Maybe<&2,Nat>}
    found)
  clip(s,scan,e,len,D.linked_length(len,a,limit,canon,size,fits),D.seek_bounds("\r\n",s,U32.to_nat(scan),U32.to_nat(e),seen))

def hit_span(+pos: U32,+rest: U32,+scan: U32,+look: U32,+e: U32,+j: U32,+old: U32,+len: U32,+cut: U32,
    head: {U32.to_nat(pos) == Nat.add(U32.to_nat(cut),U32.to_nat(rest)) : Nat},
    last: {U32.to_nat(e) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(rest),U32.to_nat(len)),
    ready_a: N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan)),
    ready_b: N.le(U32.to_nat(U32.add(rest,1)),U32.to_nat(look)),
    sa: N.le(U32.to_nat(scan),U32.to_nat(e)) & N.le(Nat.add(U32.to_nat(e),2n),U32.to_nat(old)),
    sb: N.le(U32.to_nat(look),U32.to_nat(j)) & N.le(Nat.add(U32.to_nat(j),2n),U32.to_nat(len))) ->
    Line.Span<U32.add(pos,1),e,U32.add(rest,1),j,old,len,cut>:
  (oa,ra) = sa
  (ob,rb) = sb
  +first = Compact.advance(pos,rest,1,old,len,U32.to_nat(cut),head,Line.one_room(pos,old,ia),Line.one_room(rest,len,ib))
  Line.Span{first,last,N.le_trans(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan),U32.to_nat(e),ready_a,oa),
    N.le_trans(U32.to_nat(U32.add(rest,1)),U32.to_nat(look),U32.to_nat(j),ready_b,ob),ra,rb}

def hit_at(+kind: U32,+pos: U32,+scan: U32,+e: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+limit: Nat,-stack: List<&1,R.Frame>,
    +ca: D.Shape(old,a),+cb: D.Shape(len,b),+sa: N.lt(Nat.add(U32.to_nat(old),3n),limit),
    +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit),+fits: N.le(limit,L.pow2(32n)),+width: N.lt(2n,limit),
    in_pos: N.le(U32.to_nat(cut),U32.to_nat(pos)),
    at_end: {U32.to_nat(e) == Nat.add(U32.to_nat(cut),U32.to_nat(j)) : Nat},
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(U32.sub(pos,cut)),U32.to_nat(len)),
    oa: N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan)),
    ob: N.le(U32.to_nat(U32.add(U32.sub(pos,cut),1)),U32.to_nat(U32.sub(scan,cut))),
    +old_hit: {PackedSearch.result(Bytes.find.from(D.Buf(old,a),"\r\n",scan)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>},
    +new_hit: {PackedSearch.result(Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) == Some{U32.to_nat(j)} : Maybe<&2,Nat>},
    ready: Line.Span<U32.add(pos,1),e,U32.add(U32.sub(pos,cut),1),j,old,len,cut> ->
      {Driver.buffer_shift(D.Buf(len,b),R.item(kind,U32.add(pos,1),e,D.Buf(old,a),stack),cut) ==
        R.item(kind,U32.add(U32.sub(pos,cut),1),j,D.Buf(len,b),stack) : Bytes.Bytes & R.St}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(kind,pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
      R.head.eol(kind,U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}:
  +rest = U32.sub(pos,cut)
  +look = U32.sub(scan,cut)
  +k = U32.to_nat(cut)
  +at_head = Equal.sym(Nat,Nat.add(k,U32.to_nat(rest)),U32.to_nat(pos),Search.offset_sum(pos,cut,k,{==},in_pos))
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(old,a),"\r\n",scan),(D.Buf(old,a),Some{e}),
    D.reify_result(old,a,"\r\n",scan,Some{e},old_hit)) :
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(kind,pos,stack,_),cut) ==
      R.head.eol(kind,rest,stack,Bytes.find.from(D.Buf(len,b),"\r\n",look)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(len,b),"\r\n",look),(D.Buf(len,b),Some{j}),
    D.reify_result(len,b,"\r\n",look,Some{j},new_hit)) :
    {Driver.buffer_shift(D.Buf(len,b),R.item(kind,U32.add(pos,1),e,D.Buf(old,a),stack),cut) ==
      R.head.eol(kind,rest,stack,_) : Bytes.Bytes & R.St}
  ready(hit_span(pos,rest,scan,look,e,j,old,len,cut,at_head,at_end,ia,ib,oa,ob,
    seek_room(scan,e,old,a,limit,ca,sa,fits,width,old_hit),seek_room(look,j,len,b,limit,cb,sb,fits,width,new_hit)))

def shift_end(+c: U32,+j: U32,+old: U32,+len: U32,
    length: {U32.to_nat(old) == Nat.add(U32.to_nat(c),U32.to_nat(len)) : Nat},
    +within: N.le(Nat.add(U32.to_nat(j),2n),U32.to_nat(len))) ->
    {U32.to_nat(U32.add(c,j)) == Nat.add(U32.to_nat(c),U32.to_nat(j)) : Nat}:
  +k = U32.to_nat(c)
  +y = U32.to_nat(j)
  +n = U32.to_nat(len)
  +m = U32.to_nat(old)
  +room : N.le(Nat.add(k,y),m) = (
    %Equal.sym(Nat,m,Nat.add(k,n),length) : N.le(Nat.add(k,y),_)
    N.add_le_add_left(y,n,k,N.le_of_lt(y,n,Line.line_before(j,len,within))))
  L.u32_add_nat(c,j,Driver.below_word(Nat.add(k,y),old,room))

def hit(+kind: U32,+pos: U32,+scan: U32,+j: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Compact.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    in_pos: N.le(U32.to_nat(cut),U32.to_nat(pos)),in_scan: N.le(U32.to_nat(cut),U32.to_nat(scan)),+width: N.lt(2n,limit),
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(U32.sub(pos,cut)),U32.to_nat(len)),
    oa: N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan)),
    ob: N.le(U32.to_nat(U32.add(U32.sub(pos,cut),1)),U32.to_nat(U32.sub(scan,cut))),
    +new_hit: {PackedSearch.result(Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) == Some{U32.to_nat(j)} : Maybe<&2,Nat>},
    ready: Line.Span<U32.add(pos,1),U32.add(cut,j),U32.add(U32.sub(pos,cut),1),j,old,len,cut> ->
      {Driver.buffer_shift(D.Buf(len,b),R.item(kind,U32.add(pos,1),U32.add(cut,j),D.Buf(old,a),stack),cut) ==
        R.item(kind,U32.add(U32.sub(pos,cut),1),j,D.Buf(len,b),stack) : Bytes.Bytes & R.St},
    bounds: N.le(U32.to_nat(U32.sub(scan,cut)),U32.to_nat(j)) & N.le(Nat.add(U32.to_nat(j),2n),U32.to_nat(len))) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(kind,pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
      R.head.eol(kind,U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}:
  Compact.Compacted{ca,cb,+sa,+sb,+fits,+content} = env
  (near,room) = bounds
  +c1 = Blob.shape(old,a,ca)
  +c2 = Blob.shape(len,b,cb)
  +k = U32.to_nat(cut)
  +e = U32.add(cut,j)
  +x = PackedSearch.result(Bytes.find.from(D.Buf(old,a),"\r\n",scan))
  +y = PackedSearch.result(Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut)))
  +length : {U32.to_nat(old) == Nat.add(k,U32.to_nat(len)) : Nat} = (
    %Equal.sym(Nat,k,String.length(prior),prefix) : {U32.to_nat(old) == Nat.add(_,U32.to_nat(len)) : Nat}
    Byte.length_shift(prior,old,a,len,b,limit,c1,c2,sa,sb,fits,content))
  +at_end = shift_end(cut,j,old,len,length,room)
  +old_hit : {x == Some{U32.to_nat(e)} : Maybe<&2,Nat>} = (
    %Equal.sym(Nat,U32.to_nat(e),Nat.add(k,U32.to_nat(j)),at_end) : {x == Some{_} : Maybe<&2,Nat>}
    %Equal.sym(Nat,k,String.length(prior),prefix) : {x == Some{Nat.add(_,U32.to_nat(j))} : Maybe<&2,Nat>}
    %new_hit :
      {x == Search.shift(String.length(prior),_) : Maybe<&2,Nat>}
    Search.compacted(scan,cut,prior,old,a,len,b,limit,c1,c2,sa,sb,fits,width,content,prefix,in_scan))
  hit_at(kind,pos,scan,e,j,old,a,len,b,cut,limit,stack,c1,c2,sa,sb,fits,width,in_pos,at_end,ia,ib,oa,ob,old_hit,new_hit,ready)

def seen_room(+scan: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+prior: String,+limit: Nat,
    env: Compact.Compacted<old,a,len,b,prior,limit>,width: N.lt(2n,limit),
    found: {PackedSearch.result(Bytes.find.from(D.Buf(len,b),"\r\n",scan)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>}) ->
    N.le(U32.to_nat(scan),U32.to_nat(e)) & N.le(Nat.add(U32.to_nat(e),2n),U32.to_nat(len)):
  Compact.Compacted{ca,cb,sa,sb,fits,content} = env
  seek_room(scan,e,len,b,limit,Blob.shape(len,b,cb),sb,fits,width,found)

def resolve(m: Maybe<&2,U32>,+kind: U32,+pos: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Compact.Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    in_pos: N.le(U32.to_nat(cut),U32.to_nat(pos)),in_scan: N.le(U32.to_nat(cut),U32.to_nat(scan)),+width: N.lt(2n,limit),
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(U32.sub(pos,cut)),U32.to_nat(len)),
    oa: N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan)),
    ob: N.le(U32.to_nat(U32.add(U32.sub(pos,cut),1)),U32.to_nat(U32.sub(scan,cut))),
    +result: {PackedSearch.result(Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) == PackedSearch.position(m) : Maybe<&2,Nat>},
    ready: @+j: U32 -> Line.Span<U32.add(pos,1),U32.add(cut,j),U32.add(U32.sub(pos,cut),1),j,old,len,cut> ->
      {Driver.buffer_shift(D.Buf(len,b),R.item(kind,U32.add(pos,1),U32.add(cut,j),D.Buf(old,a),stack),cut) ==
        R.item(kind,U32.add(U32.sub(pos,cut),1),j,D.Buf(len,b),stack) : Bytes.Bytes & R.St}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(kind,pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
      R.head.eol(kind,U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}:
  match m:
    case None{}:
      miss(kind,pos,scan,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,result)
    case Some{+j}:
      hit(kind,pos,scan,j,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,oa,ob,result,ready(j),
        seen_room(U32.sub(scan,cut),j,old,a,len,b,prior,limit,env,width,result))

def header(+kind: U32,+pos: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Compact.Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    in_pos: N.le(U32.to_nat(cut),U32.to_nat(pos)),in_scan: N.le(U32.to_nat(cut),U32.to_nat(scan)),width: N.lt(2n,limit),
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(U32.sub(pos,cut)),U32.to_nat(len)),
    oa: N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan)),
    ob: N.le(U32.to_nat(U32.add(U32.sub(pos,cut),1)),U32.to_nat(U32.sub(scan,cut))),
    ready: @+j: U32 -> Line.Span<U32.add(pos,1),U32.add(cut,j),U32.add(U32.sub(pos,cut),1),j,old,len,cut> ->
      {Driver.buffer_shift(D.Buf(len,b),R.item(kind,U32.add(pos,1),U32.add(cut,j),D.Buf(old,a),stack),cut) ==
        R.item(kind,U32.add(U32.sub(pos,cut),1),j,D.Buf(len,b),stack) : Bytes.Bytes & R.St}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(kind,pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
      R.head.eol(kind,U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}:
  +s = U32.sub(scan,cut)
  +m = Hub.find_from_tree(len,b,"\r\n",s)
  +found = Equal.cong(Bytes.Bytes & Maybe<&2,U32>,Maybe<&2,Nat>,PackedSearch.result,
    Bytes.find.from(D.Buf(len,b),"\r\n",s),(D.Buf(len,b),m),Hub.find_from_bridge(len,b,"\r\n",s))
  resolve(m,kind,pos,scan,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,oa,ob,found,ready)

def line(+kind: Tag.Line,+pos: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Compact.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    in_pos: N.le(U32.to_nat(cut),U32.to_nat(pos)),in_scan: N.le(U32.to_nat(cut),U32.to_nat(scan)),width: N.lt(2n,limit),
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(U32.sub(pos,cut)),U32.to_nat(len)),
    oa: N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan)),
    ob: N.le(U32.to_nat(U32.add(U32.sub(pos,cut),1)),U32.to_nat(U32.sub(scan,cut)))) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(Tag.tag(kind),pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
      R.head.eol(Tag.tag(kind),U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}:
  header(Tag.tag(kind),pos,scan,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,oa,ob,
    j => span => Line.complete(kind,U32.add(pos,1),U32.add(cut,j),U32.add(U32.sub(pos,cut),1),j,old,a,len,b,cut,prior,limit,stack,env,prefix,span))
