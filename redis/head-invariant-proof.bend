import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./transition-invariant-proof.bend as Inv
import ./transition-rebase-proof.bend as Step
import ./header-dispatch-proof.bend as Tag
import ./head-rebase-proof.bend as Head
import ./head-step-rebase-proof.bend as HeadStep
import ./line-step-rebase-proof.bend as Line
import ./line-rebase-proof.bend as LineR
import ./item-invariant-proof.bend as I
import ./item-prefix-proof.bend as Item
import ./blob-prefix-proof.bend as Blob
import ./decoder-entry-proof.bend as E
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as PackedSearch
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Static bounds on the packed search kernel, independent of the next reply.
type Env<-len: U32,-a: Tree.Tree<U32>,-limit: Nat> is Data:
  Env{canon: D.Shape(len,a),size: N.lt(Nat.add(U32.to_nat(len),3n),limit),fits: N.le(limit,L.pow2(32n)),width: N.lt(2n,limit)}

def max_pick(yes: Bool,+x: U32,+y: U32,test: {U32.is_lt(x,y) == yes : Bool}) ->
    N.le(U32.to_nat(x),U32.to_nat(Bool.pick(U32,yes,y,x))):
  match yes:
    case False{}: N.le_refl(U32.to_nat(x))
    case True{}:
      N.le_of_lt(U32.to_nat(x),U32.to_nat(y),(%L.u32_is_lt_nat(x,y) : {_ == True{} : Bool}; test))

def max_near(+x: U32,+y: U32) -> N.le(U32.to_nat(x),U32.to_nat(U32.max(x,y))):
  %Equal.sym(U32,U32.max(x,y),Bool.pick(U32,U32.is_lt(x,y),y,x),Head.max_unfold(x,y)) : N.le(U32.to_nat(x),U32.to_nat(_))
  max_pick(U32.is_lt(x,y),x,y,{==})

def miss(+t: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    start: N.le(U32.to_nat(cut),U32.to_nat(i)),inside: N.lt(U32.to_nat(i),U32.to_nat(len)),known: {R.known(t) == True{} : Bool}) ->
    Inv.Follows(R.head.eol(t,i,stack,(D.Buf(len,a),None{})),len,a,cut):
  +s = U32.add(i,1)
  +p = U32.sub(len,1)
  +scan = U32.max(s,p)
  Inv.given(R.SWait{R.SLine{t,i,scan,stack}},len,a,cut,Step.LineReady{inside,start,max_near(s,p),N.le_refl(U32.to_nat(scan)),known})

def item(+t: U32,view: Tag.TagView<t,R.known(t)>,+s: U32,+e: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    after: Step.Cursor<U32.add(e,2),len,cut>,inside: N.lt(U32.to_nat(s),U32.to_nat(len)),yes: {R.known(t) == True{} : Bool}) ->
    Inv.Follows(R.item(t,s,e,D.Buf(len,a),stack),len,a,cut):
  match view:
    case Tag.KnownTag{tag,at,_}:
      %at : Inv.Follows(R.item(_,s,e,D.Buf(len,a),stack),len,a,cut)
      I.item(tag,s,e,len,a,cut,stack,after,inside)
    case Tag.UnknownTag{no}:
      Empty.absurd(Inv.Follows(R.item(t,s,e,D.Buf(len,a),stack),len,a,cut),
        E.impossible(Equal.trans(Bool,False{},R.known(t),True{},Equal.sym(Bool,R.known(t),False{},no),yes)))

def hit(+t: U32,+i: U32,+scan: U32,+e: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    start: N.le(U32.to_nat(cut),U32.to_nat(i)),inside: N.lt(U32.to_nat(i),U32.to_nat(len)),known: {R.known(t) == True{} : Bool},
    look: N.le(U32.to_nat(U32.add(i,1)),U32.to_nat(scan)),
    room: N.le(U32.to_nat(scan),U32.to_nat(e)) & N.le(Nat.add(U32.to_nat(e),2n),U32.to_nat(len))) ->
    Inv.Follows(R.head.eol(t,i,stack,(D.Buf(len,a),Some{e})),len,a,cut):
  (near,+fit) = room
  +s = U32.add(i,1)
  +u = U32.to_nat(s)
  +x = U32.to_nat(i)
  +y = U32.to_nat(e)
  +k = U32.to_nat(cut)
  +from = N.le_trans(u,U32.to_nat(scan),y,look,near)
  +i2 = U32.add(e,2)
  +advanced = Blob.add_bounded(e,2,len,fit)
  +after : N.le(k,U32.to_nat(U32.add(e,2))) = (
    %Equal.sym(Nat,U32.to_nat(i2),Nat.add(y,2n),advanced) : N.le(k,_)
    N.le_trans(k,x,Nat.add(y,2n),start,
      N.le_trans(x,u,Nat.add(y,2n),Line.next_index(i,len,inside),N.le_trans(u,y,Nat.add(y,2n),from,N.le_add_right(y,2n)))))
  +upper : N.le(U32.to_nat(i2),U32.to_nat(len)) =
    (%Equal.sym(Nat,U32.to_nat(i2),Nat.add(y,2n),advanced) : N.le(_,U32.to_nat(len)); fit)
  item(t,Tag.view(t),s,e,len,a,cut,stack,Step.Cursor{after,upper},N.lt_of_le_of_lt(u,y,U32.to_nat(len),from,LineR.line_before(e,len,fit)),known)

def seek_case(m: Maybe<&2,U32>,+t: U32,+i: U32,+scan: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,
    stack: List<&1,R.Frame>,env: Env<len,a,limit>,ready: Step.LineReady<t,i,scan,len,cut>,
    found: {PackedSearch.result(Bytes.find.from(D.Buf(len,a),"\r\n",scan)) == PackedSearch.position(m) : Maybe<&2,Nat>}) ->
    Inv.Follows(R.head.eol(t,i,stack,(D.Buf(len,a),m)),len,a,cut):
  match m:
    case None{}:
      Step.LineReady{inside,start,look,cap,known} = ready
      miss(t,i,len,a,cut,stack,start,inside,known)
    case Some{+e}:
      Env{canon,size,fits,width} = env
      Step.LineReady{inside,start,look,cap,known} = ready
      hit(t,i,scan,e,len,a,cut,stack,start,inside,known,look,Head.seek_room(scan,e,len,a,limit,canon,size,fits,width,found))

def seek(m: Maybe<&2,U32>,+t: U32,+i: U32,+scan: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,
    stack: List<&1,R.Frame>,env: Env<len,a,limit>,ready: Step.LineReady<t,i,scan,len,cut>,
    +found: {Bytes.find.from(D.Buf(len,a),"\r\n",scan) == (D.Buf(len,a),m) : Bytes.Bytes & Maybe<&2,U32>}) ->
    Inv.Follows(R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,a),"\r\n",scan)),len,a,cut):
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(len,a),"\r\n",scan),(D.Buf(len,a),m),found) :
    Inv.Follows(R.head.eol(t,i,stack,_),len,a,cut)
  seek_case(m,t,i,scan,len,a,cut,limit,stack,env,ready,
    Equal.cong(Bytes.Bytes & Maybe<&2,U32>,Maybe<&2,Nat>,PackedSearch.result,
      Bytes.find.from(D.Buf(len,a),"\r\n",scan),(D.Buf(len,a),m),found))

def line(+t: U32,+i: U32,+scan: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,
    stack: List<&1,R.Frame>,env: Env<len,a,limit>,ready: Step.LineReady<t,i,scan,len,cut>) ->
    Inv.Follows(R.head.eol(t,i,stack,Bytes.find.from(D.Buf(len,a),"\r\n",scan)),len,a,cut):
  seek(Hub.find_from_tree(len,a,"\r\n",scan),t,i,scan,len,a,cut,limit,stack,env,ready,Hub.find_from_bridge(len,a,"\r\n",scan))

def missing(end: Bool,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,start: Step.Cursor<i,len,cut>) ->
    Inv.Follows((D.Buf(len,a),R.head.missing(end,i,stack)),len,a,cut):
  match end:
    case True{}: Inv.given(R.SWait{R.SHead{i,stack}},len,a,cut,start)
    case False{}: Inv.given(R.SBad{},len,a,cut,Unit{})

def classify(known: Bool,+t: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,stack: List<&1,R.Frame>,
    env: Env<len,a,limit>,start: Step.Cursor<i,len,cut>,inside: N.lt(U32.to_nat(i),U32.to_nat(len)),eq: {R.known(t) == known : Bool}) ->
    Inv.Follows(R.head.known(known,t,i,stack,D.Buf(len,a)),len,a,cut):
  match known:
    case False{}: missing(U32.is_eq(t,256),i,len,a,cut,stack,start)
    case True{}:
      Step.Cursor{lower,upper} = start
      +scan = U32.add(i,1)
      line(t,i,scan,len,a,cut,limit,stack,env,Step.LineReady{inside,lower,N.le_refl(U32.to_nat(scan)),max_near(scan,U32.sub(len,1)),eq})

def head_fit(inside: Bool,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,stack: List<&1,R.Frame>,
    env: Env<len,a,limit>,start: Step.Cursor<i,len,cut>,+h: {Nat.is_lt(U32.to_nat(i),U32.to_nat(len)) == inside : Bool}) ->
    Inv.Follows(R.head(i,stack,R.byte(D.Buf(len,a),i)),len,a,cut):
  match inside:
    case False{}:
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,a),i),(D.Buf(len,a),256),
        HeadStep.outside_byte(i,len,a,N.le_of_not_lt(U32.to_nat(i),U32.to_nat(len),h))) : Inv.Follows(R.head(i,stack,_),len,a,cut)
      missing(True{},i,len,a,cut,stack,start)
    case True{}:
      +t = Packed.peek(a,i)
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,a),i),(D.Buf(len,a),t),Item.byte_pair(len,a,i,h)) : Inv.Follows(R.head(i,stack,_),len,a,cut)
      classify(R.known(t),t,i,len,a,cut,limit,stack,env,start,h,{==})

def head(+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,+limit: Nat,stack: List<&1,R.Frame>,
    env: Env<len,a,limit>,start: Step.Cursor<i,len,cut>) -> Inv.Follows(R.head(i,stack,R.byte(D.Buf(len,a),i)),len,a,cut):
  head_fit(Nat.is_lt(U32.to_nat(i),U32.to_nat(len)),i,len,a,cut,limit,stack,env,start,{==})
