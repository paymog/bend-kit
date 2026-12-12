import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./line-prefix-proof.bend as Line
import ./blob-prefix-proof.bend as Blob
import ./blob-step-append-proof.bend as Move
import ./run-fuel-proof.bend as Fuel
import ./nonpark-proof.bend as Stop
import ./header-dispatch-proof.bend as Tag
import ./line-rebase-proof.bend as LR
import ./head-step-rebase-proof.bend as Rebase
import ./item-prefix-proof.bend as Item
import ./numeric-prefix-proof.bend as Num
import ./decoder-entry-proof.bend as E
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../bytes/search-proof.bend as Search
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../lemmas/lemmas.bend as Max

def blob_item(kind: Item.BlobKind,+s: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    -stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,
    same: {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),s,e)) : R.Num}) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.item(Line.blob_byte(kind),s,e,D.Buf(old,a),stack),
      R.item(Line.blob_byte(kind),s,e,D.Buf(len,b),stack)>:
  match kind:
    case Item.BulkKind{}: Move.header(Item.BulkKind{},s,e,U32.add(e,2),old,a,len,b,tail,limit,stack,env,same)
    case Item.ErrorKind{}: Move.header(Item.ErrorKind{},s,e,U32.add(e,2),old,a,len,b,tail,limit,stack,env,same)
    case Item.VerbatimKind{}: Move.header(Item.VerbatimKind{},s,e,U32.add(e,2),old,a,len,b,tail,limit,stack,env,same)

def item(tag: Tag.Tag,+s: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    -stack: List<&1,R.Frame>,+env: Blob.Extension<old,a,len,b,tail,limit>,
    start: N.le(U32.to_nat(s),U32.to_nat(e)),end: N.lt(U32.to_nat(e),U32.to_nat(old))) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.item(Tag.code(tag),s,e,D.Buf(old,a),stack),R.item(Tag.code(tag),s,e,D.Buf(len,b),stack)>:
  match tag:
    case Tag.LineTag{+kind}: Move.Same{Line.complete(kind,s,e,old,a,len,b,tail,limit,stack,env,start,end),Stop.item(kind,s,e,D.Buf(old,a),stack)}
    case Tag.BlobTag{kind}:
      blob_item(kind,s,e,old,a,len,b,tail,limit,stack,env,Line.same_num(s,e,old,a,len,b,tail,limit,env,start,end))

def known_item(+t: U32,view: Tag.TagView<t,R.known(t)>,+s: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,
    start: N.le(U32.to_nat(s),U32.to_nat(e)),end: N.lt(U32.to_nat(e),U32.to_nat(old)),ok: {R.known(t) == True{} : Bool}) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.item(t,s,e,D.Buf(old,a),stack),R.item(t,s,e,D.Buf(len,b),stack)>:
  match view:
    case Tag.KnownTag{tag,at,_}:
      %at : Move.Move<D.Buf(old,a),D.Buf(len,b),R.item(_,s,e,D.Buf(old,a),stack),R.item(_,s,e,D.Buf(len,b),stack)>
      item(tag,s,e,old,a,len,b,tail,limit,stack,env,start,end)
    case Tag.UnknownTag{no}:
      Empty.absurd(Move.Move<D.Buf(old,a),D.Buf(len,b),R.item(t,s,e,D.Buf(old,a),stack),R.item(t,s,e,D.Buf(len,b),stack)>,
        E.impossible(Equal.trans(Bool,False{},R.known(t),True{},Equal.sym(Bool,R.known(t),False{},no),ok)))

def hit_bounds(+t: U32,+i: U32,+scan: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit),
    look: N.le(U32.to_nat(U32.add(i,1)),U32.to_nat(scan)),known: {R.known(t) == True{} : Bool},
    +seen: {Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",scan)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>},
    bounds: N.le(2n,String.length(Bytes.to_string(D.Buf(old,a)))) &
      N.le(U32.to_nat(scan),Nat.sub(String.length(Bytes.to_string(D.Buf(old,a))),2n)) &
      N.le(U32.to_nat(scan),U32.to_nat(e)) & N.le(Nat.add(U32.to_nat(e),2n),String.length(Bytes.to_string(D.Buf(old,a))))) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head.eol(t,i,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),
      R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",scan))>:
  Blob.Extension{ca,cb,+sa,sb,+fits,extends,joined} = env
  (fit,range,near,last) = bounds
  +s = U32.add(i,1)
  +na = Blob.shape(old,a,ca)
  +nb = Blob.shape(len,b,cb)
  +within : N.le(Nat.add(U32.to_nat(e),2n),U32.to_nat(old)) =
    (%D.linked_length(old,a,limit,na,sa,fits) : N.le(Nat.add(U32.to_nat(e),2n),_); last)
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(old,a),"\r\n",scan),(D.Buf(old,a),Some{e}),D.reify_result(old,a,"\r\n",scan,Some{e},seen)) :
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head.eol(t,i,stack,_),R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",scan))>
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(len,b),"\r\n",scan),(D.Buf(len,b),Some{e}),
    D.keep_delimiter(scan,e,old,a,len,b,tail,limit,na,nb,sa,sb,fits,width,joined,fit,range,seen)) :
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.item(t,s,e,D.Buf(old,a),stack),R.head.eol(t,i,stack,_)>
  known_item(t,Tag.view(t),s,e,old,a,len,b,tail,limit,stack,env,
    N.le_trans(U32.to_nat(s),U32.to_nat(scan),U32.to_nat(e),look,near),LR.line_before(e,old,within),known)

def hit(+t: U32,+i: U32,+scan: U32,+e: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Blob.Extension<old,a,len,b,tail,limit>,+width: N.lt(2n,limit),
    look: N.le(U32.to_nat(U32.add(i,1)),U32.to_nat(scan)),known: {R.known(t) == True{} : Bool},
    +seen: {Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",scan)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>}) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head.eol(t,i,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),
      R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",scan))>:
  Blob.Extension{ca,cb,sa,sb,fits,extends,joined} = env
  +p = Bytes.to_string(D.Buf(old,a))
  +found : {Search.seek(p,"\r\n",U32.to_nat(scan)) == Some{U32.to_nat(e)} : Maybe<&2,Nat>} = (
    %Search.seek_linked_tree(old,a,"\r\n",scan,Blob.shape(old,a,ca),limit,sa,fits,width) : {_ == Some{U32.to_nat(e)} : Maybe<&2,Nat>}
    seen)
  hit_bounds(t,i,scan,e,old,a,len,b,tail,limit,stack,env,width,look,known,seen,D.seek_bounds("\r\n",p,U32.to_nat(scan),U32.to_nat(e),found))

def to_nat_le(+a: U32,+b: U32,h: {U32.is_le(a,b) == True{} : Bool}) -> N.le(U32.to_nat(a),U32.to_nat(b)):
  %L.u32_is_le_nat(a,b) : {_ == True{} : Bool}
  h

def to_word_le(+a: U32,+b: U32,h: N.le(U32.to_nat(a),U32.to_nat(b))) -> {U32.is_le(a,b) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_le(a,b),Nat.is_le(U32.to_nat(a),U32.to_nat(b)),L.u32_is_le_nat(a,b)) : {_ == True{} : Bool}
  h

def repark(+s: U32,+scan: U32,+p: U32,near: N.le(U32.to_nat(s),U32.to_nat(scan)),
    cap: N.le(U32.to_nat(scan),U32.to_nat(U32.max(s,p)))) -> {U32.max(scan,p) == U32.max(s,p) : U32}:
  +a = U32.max(scan,p)
  +b = U32.max(s,p)
  +ar = Max.u32_max_le(scan,p,b,to_word_le(scan,b,cap),Max.u32_le_max_r(s,p))
  +bs = N.le_trans(U32.to_nat(s),U32.to_nat(scan),U32.to_nat(a),near,to_nat_le(scan,a,Max.u32_le_max_l(scan,p)))
  L.u32_to_nat_inj(a,b,N.le_antisymm(U32.to_nat(a),U32.to_nat(b),to_nat_le(a,b,ar),
    to_nat_le(b,a,Max.u32_max_le(s,p,a,to_word_le(s,a,bs),Max.u32_le_max_r(scan,p)))))

def replay(+f: Nat,+t: U32,+i: U32,+scan: U32,+park: U32,+seek: U32,+len: U32,+b: Tree.Tree<U32>,-stack: List<&1,R.Frame>,
    at: {seek == park : U32},
    +e: {Bytes.find.from(D.Buf(len,b),"\r\n",scan) == Bytes.find.from(D.Buf(len,b),"\r\n",seek) : Bytes.Bytes & Maybe<&2,U32>}) ->
    Move.Resume(f,R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",scan)),(D.Buf(len,b),R.SLine{t,i,park,stack})):
  %at : Move.Resume(f,R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",scan)),(D.Buf(len,b),R.SLine{t,i,_,stack}))
  -x = Bytes.find.from(D.Buf(len,b),"\r\n",scan)
  -y = Bytes.find.from(D.Buf(len,b),"\r\n",seek)
  (D.line_state(f,t,i,scan,seek,stack,len,b,e),
    Equal.cong(Bytes.Bytes & Maybe<&2,U32>,Bool,r => Fuel.halted(f,R.head.eol(t,i,stack,r)),x,y,e))

def miss(+t: U32,+i: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit),
    inside: N.lt(U32.to_nat(i),U32.to_nat(old)),suffix: D.Suffix<tail>,
    near: N.le(U32.to_nat(U32.add(i,1)),U32.to_nat(scan)),
    cap: N.le(U32.to_nat(scan),U32.to_nat(U32.max(U32.add(i,1),U32.sub(old,1)))),
    +seen: {Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",scan)) == None{} : Maybe<&2,Nat>}) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head.eol(t,i,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),
      R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",scan))>:
  Blob.Extension{ca,cb,sa,sb,fits,extends,joined} = env
  +s = U32.add(i,1)
  +p = U32.sub(old,1)
  +pos = N.le_trans(1n,1n+U32.to_nat(i),U32.to_nat(old),N.succ_le_succ(0n,U32.to_nat(i),N.zero_le(U32.to_nat(i))),
    N.succ_le_of_lt(U32.to_nat(i),U32.to_nat(old),inside))
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(old,a),"\r\n",scan),(D.Buf(old,a),None{}),D.reify_result(old,a,"\r\n",scan,None{},seen)) :
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head.eol(t,i,stack,_),R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",scan))>
  Move.Parked{R.SLine{t,i,U32.max(s,p),stack},{==},{==},f => replay(f,t,i,scan,U32.max(s,p),U32.max(scan,p),len,b,stack,repark(s,scan,p,near,cap),
    D.resume_crlf_suffix(scan,old,a,len,b,tail,limit,Blob.shape(old,a,ca),Blob.shape(len,b,cb),sa,sb,fits,width,pos,joined,suffix,seen))}

def seek(m: Maybe<&2,U32>,+t: U32,+i: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit),
    inside: N.lt(U32.to_nat(i),U32.to_nat(old)),suffix: D.Suffix<tail>,
    near: N.le(U32.to_nat(U32.add(i,1)),U32.to_nat(scan)),
    cap: N.le(U32.to_nat(scan),U32.to_nat(U32.max(U32.add(i,1),U32.sub(old,1)))),known: {R.known(t) == True{} : Bool},
    seen: {Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",scan)) == Search.position(m) : Maybe<&2,Nat>}) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head.eol(t,i,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),
      R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",scan))>:
  match m:
    case None{}: miss(t,i,scan,old,a,len,b,tail,limit,stack,env,width,inside,suffix,near,cap,seen)
    case Some{+e}: hit(t,i,scan,e,old,a,len,b,tail,limit,stack,env,width,near,known,seen)

def line(+t: U32,+i: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit),
    inside: N.lt(U32.to_nat(i),U32.to_nat(old)),suffix: D.Suffix<tail>,
    near: N.le(U32.to_nat(U32.add(i,1)),U32.to_nat(scan)),
    cap: N.le(U32.to_nat(scan),U32.to_nat(U32.max(U32.add(i,1),U32.sub(old,1)))),known: {R.known(t) == True{} : Bool}) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head.eol(t,i,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),
      R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,b),"\r\n",scan))>:
  +m = Hub.find_from_tree(old,a,"\r\n",scan)
  +seen = Equal.cong(Bytes.Bytes & Maybe<&2,U32>,Maybe<&2,Nat>,Search.result,
    Bytes.find.from(D.Buf(old,a),"\r\n",scan),(D.Buf(old,a),m),Hub.find_from_bridge(old,a,"\r\n",scan))
  seek(m,t,i,scan,old,a,len,b,tail,limit,stack,env,width,inside,suffix,near,cap,known,seen)

def no_sentinel(eq: Bool,+t: U32,small: {U32.is_lt(t,256) == True{} : Bool},at: {U32.is_eq(t,256) == eq : Bool}) ->
    {eq == False{} : Bool}:
  match eq:
    case False{}: {==}
    case True{}:
      +p = U32.to_nat(t)
      +q = U32.to_nat(256)
      +same : {Nat.is_eq(p,q) == True{} : Bool} = (%L.u32_is_eq_nat(t,256) : {_ == True{} : Bool}; at)
      +word = L.u32_to_nat_inj(t,256,N.eq_of_is_eq(p,q,same))
      +bad = Equal.trans(Bool,False{},U32.is_lt(t,256),True{},
        Equal.cong(U32,Bool,x => U32.is_lt(x,256),256,t,Equal.sym(U32,t,256,word)),small)
      Empty.absurd({True{} == False{} : Bool},Fuel.contradiction(bad))

def known_head(yes: Bool,+t: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit),
    inside: N.lt(U32.to_nat(i),U32.to_nat(old)),suffix: D.Suffix<tail>,known: {R.known(t) == yes : Bool},
    small: {U32.is_lt(t,256) == True{} : Bool}) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head.known(yes,t,i,stack,D.Buf(old,a)),R.head.known(yes,t,i,stack,D.Buf(len,b))>:
  match yes:
    case False{}:
      %Equal.sym(Bool,U32.is_eq(t,256),False{},no_sentinel(U32.is_eq(t,256),t,small,{==})) :
        Move.Move<D.Buf(old,a),D.Buf(len,b),(D.Buf(old,a),R.head.missing(_,i,stack)),(D.Buf(len,b),R.head.missing(_,i,stack))>
      Move.Same{{==},Unit{}}
    case True{}:
      +s = U32.add(i,1)
      line(t,i,s,old,a,len,b,tail,limit,stack,env,width,inside,suffix,N.le_refl(U32.to_nat(s)),
        to_nat_le(s,U32.max(s,U32.sub(old,1)),Max.u32_le_max_l(s,U32.sub(old,1))),known)

def head_case(inside: Bool,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +tail: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit),
    suffix: D.Suffix<tail>,+test: {Nat.is_lt(U32.to_nat(i),U32.to_nat(old)) == inside : Bool}) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head(i,stack,R.byte(D.Buf(old,a),i)),R.head(i,stack,R.byte(D.Buf(len,b),i))>:
  match inside:
    case False{}:
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(old,a),i),(D.Buf(old,a),256),
        Rebase.outside_byte(i,old,a,N.le_of_not_lt(U32.to_nat(i),U32.to_nat(old),test))) :
        Move.Move<D.Buf(old,a),D.Buf(len,b),R.head(i,stack,_),R.head(i,stack,R.byte(D.Buf(len,b),i))>
      Move.Parked{R.SHead{i,stack},{==},{==},f => ({==},{==})}
    case True{}:
      +x = Packed.peek(a,i)
      +y = Packed.peek(b,i)
      +ib = N.lt_of_lt_of_le(U32.to_nat(i),U32.to_nat(old),U32.to_nat(len),test,Blob.increasing(old,a,len,b,tail,limit,env))
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(old,a),i),(D.Buf(old,a),x),Item.byte_pair(old,a,i,test)) :
        Move.Move<D.Buf(old,a),D.Buf(len,b),R.head(i,stack,_),R.head(i,stack,R.byte(D.Buf(len,b),i))>
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,b),i),(D.Buf(len,b),y),Item.byte_pair(len,b,i,ib)) :
        Move.Move<D.Buf(old,a),D.Buf(len,b),R.head(i,stack,(D.Buf(old,a),x)),R.head(i,stack,_)>
      %Blob.same_peek(i,old,a,len,b,tail,limit,env,test) :
        Move.Move<D.Buf(old,a),D.Buf(len,b),R.head(i,stack,(D.Buf(old,a),x)),R.head(i,stack,(D.Buf(len,b),_))>
      known_head(R.known(x),x,i,old,a,len,b,tail,limit,stack,env,width,test,suffix,{==},Packed.peek_small(a,i))

def head(+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    -stack: List<&1,R.Frame>,env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit),suffix: D.Suffix<tail>) ->
    Move.Move<D.Buf(old,a),D.Buf(len,b),R.head(i,stack,R.byte(D.Buf(old,a),i)),R.head(i,stack,R.byte(D.Buf(len,b),i))>:
  head_case(Nat.is_lt(U32.to_nat(i),U32.to_nat(old)),i,old,a,len,b,tail,limit,stack,env,width,suffix,{==})
