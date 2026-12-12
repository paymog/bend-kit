import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./step-progress-proof.bend as P
import ./transition-rebase-proof.bend as Step
import ./blob-invariant-proof.bend as Blob
import ./header-dispatch-proof.bend as Tag
import ./line-prefix-proof.bend as Line
import ./numeric-prefix-proof.bend as Num
import ./item-prefix-proof.bend as Item
import ./length-range-proof.bend as Count
import ./payload-prefix-proof.bend as Payload
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def failed(+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,-stack: List<&1,R.Frame>) ->
    P.Edge((D.Buf(len,a),R.SBad{}),len,a,cut,stack,U32.to_nat(i)):
  P.given(R.SBad{},len,a,cut,stack,U32.to_nat(i),Unit{},Unit{})

def finished(v: R.Val,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,h: Step.Cursor<i,len,cut>) ->
    P.Edge((D.Buf(len,a),R.SDone{v,i,stack}),len,a,cut,stack,U32.to_nat(i)):
  P.given(R.SDone{v,i,stack},len,a,cut,stack,U32.to_nat(i),h,(N.le_refl(U32.to_nat(i)),{==}))

def finish(m: Maybe<&1,R.Val>,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) -> P.Edge((D.Buf(len,a),R.int.done(m,i,stack)),len,a,cut,stack,U32.to_nat(i)):
  match m:
    case None{}: failed(i,len,a,cut,stack)
    case Some{v}: finished(v,i,len,a,cut,stack,h)

def null(ok: Bool,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) -> P.Edge((D.Buf(len,a),R.null.st(ok,i,stack)),len,a,cut,stack,U32.to_nat(i)):
  match ok:
    case False{}: failed(i,len,a,cut,stack)
    case True{}: finished(R.Null{},i,len,a,cut,stack,h)

def boolean(ok: Bool,+v: Bool,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) -> P.Edge((D.Buf(len,a),R.boolean.done(ok,v,i,stack)),len,a,cut,stack,U32.to_nat(i)):
  match ok:
    case False{}: failed(i,len,a,cut,stack)
    case True{}: finished(R.Boolean{v},i,len,a,cut,stack,h)

def ag_open(empty: Bool,+k: U32,+left: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) -> P.Edge((D.Buf(len,a),R.agg.open(empty,k,left,i,stack)),len,a,cut,stack,U32.to_nat(i)):
  match empty:
    case False{}: P.given(R.SHead{i,Con{R.Frame{k,left,Nil{}},stack}},len,a,cut,stack,U32.to_nat(i),h,(N.le_refl(U32.to_nat(i)),{==}))
    case True{}: finished(R.kind.val(k,Nil{}),i,len,a,cut,stack,h)

def ag_bad(bad: Bool,+k: U32,+n: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) -> P.Edge((D.Buf(len,a),R.agg.bad(bad,k,n,i,stack)),len,a,cut,stack,U32.to_nat(i)):
  match bad:
    case True{}: failed(i,len,a,cut,stack)
    case False{}: ag_open(U32.is_eq(R.agg.left(k,n),0),k,R.agg.left(k,n),i,len,a,cut,stack,h)

def ag_nil(nil: Bool,+k: U32,+n: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) -> P.Edge((D.Buf(len,a),R.agg.nil(nil,k,n,i,stack)),len,a,cut,stack,U32.to_nat(i)):
  match nil:
    case True{}: null(U32.is_eq(k,0),i,len,a,cut,stack,h)
    case False{}: ag_bad(U32.is_eq(n,4294967294),k,n,i,len,a,cut,stack,h)

def blob_length(is_nil: Bool,bad: Bool,+num: R.Num,+kind: Item.BlobKind,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,
    stack: List<&1,R.Frame>,h: Step.Cursor<i,len,cut>,
    nil_eq: {U32.is_eq(R.len.of(num),4294967295) == is_nil : Bool},+bad_eq: {U32.is_eq(R.len.of(num),4294967294) == bad : Bool}) ->
    P.Edge(R.blob.nil(is_nil,Item.blob_tag(kind),R.len.of(num),i,stack,D.Buf(len,a)),len,a,cut,stack,U32.to_nat(i)):
  match is_nil bad:
    case True{} _: null(U32.is_eq(Item.blob_tag(kind),0),i,len,a,cut,stack,h)
    case False{} True{}:
      +n = R.len.of(num)
      %Equal.sym(Bool,U32.is_eq(n,4294967294),True{},bad_eq) : P.Edge(R.blob.bad(_,Item.blob_tag(kind),n,i,stack,D.Buf(len,a)),len,a,cut,stack,U32.to_nat(i))
      failed(i,len,a,cut,stack)
    case False{} False{}:
      +n = R.len.of(num)
      +p = U32.to_nat(i)
      %Equal.sym(Bool,U32.is_eq(n,4294967294),False{},bad_eq) : P.Edge(R.blob.bad(_,Item.blob_tag(kind),n,i,stack,D.Buf(len,a)),len,a,cut,stack,p)
      P.lower(R.blob.room(Item.blob_tag(kind),n,i,stack,Bytes.length(D.Buf(len,a))),len,a,cut,stack,Nat.add(p,2n),p,
        Blob.blob_edge(kind,i,n,len,a,cut,stack,h,Count.live(num,nil_eq,bad_eq)),N.le_add_right(p,2n))

def text(+k: U32,+s: U32,+e: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) ->
    P.Edge(R.line.st(k,i,stack,Bytes.slice(D.Buf(len,a),s,U32.sub(e,s))),len,a,cut,stack,U32.to_nat(i)):
  +n = U32.sub(e,s)
  -p = Bytes.snd(Bytes.slice(D.Buf(len,a),s,n))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,a),s,n),(D.Buf(len,a),p),Payload.slice_pair(s,n,len,a)) :
    P.Edge(R.line.st(k,i,stack,_),len,a,cut,stack,U32.to_nat(i))
  finished(R.line.val(k,Bytes.snd(Bytes.slice(D.Buf(len,a),s,n))),i,len,a,cut,stack,h)

def int(+s: U32,+e: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) -> P.Edge(R.int.st(i,stack,R.num(D.Buf(len,a),s,e)),len,a,cut,stack,U32.to_nat(i)):
  +p = Num.take_num(R.num(D.Buf(len,a),s,e))
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,a),s,e),(D.Buf(len,a),p),Num.num_pair(len,a,s,e)) :
    P.Edge(R.int.st(i,stack,_),len,a,cut,stack,U32.to_nat(i))
  finish(R.int.of(p),i,len,a,cut,stack,h)

def aggregate(+k: U32,+s: U32,+e: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) -> P.Edge(R.agg.st(k,i,stack,R.num(D.Buf(len,a),s,e)),len,a,cut,stack,U32.to_nat(i)):
  +p = Num.take_num(R.num(D.Buf(len,a),s,e))
  +n = R.len.of(p)
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,a),s,e),(D.Buf(len,a),p),Num.num_pair(len,a,s,e)) :
    P.Edge(R.agg.st(k,i,stack,_),len,a,cut,stack,U32.to_nat(i))
  ag_nil(U32.is_eq(n,4294967295),k,n,i,len,a,cut,stack,h)

def blob(+k: Item.BlobKind,+s: U32,+e: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>) -> P.Edge(R.blob.st(Item.blob_tag(k),i,stack,R.num(D.Buf(len,a),s,e)),len,a,cut,stack,U32.to_nat(i)):
  +p = Num.take_num(R.num(D.Buf(len,a),s,e))
  +n = R.len.of(p)
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,a),s,e),(D.Buf(len,a),p),Num.num_pair(len,a,s,e)) :
    P.Edge(R.blob.st(Item.blob_tag(k),i,stack,_),len,a,cut,stack,U32.to_nat(i))
  blob_length(U32.is_eq(n,4294967295),U32.is_eq(n,4294967294),p,k,i,len,a,cut,stack,h,{==},{==})

def bool_item(+s: U32,+e: U32,+i: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<i,len,cut>,inside: N.lt(U32.to_nat(s),U32.to_nat(len))) ->
    P.Edge(R.boolean.st(i,stack,U32.is_eq(e,U32.add(s,1)),R.byte(D.Buf(len,a),s)),len,a,cut,stack,U32.to_nat(i)):
  +c = Packed.peek(a,s)
  +v = U32.is_eq(c,116)
  +ok = Bool.and(U32.is_eq(e,U32.add(s,1)),Bool.or(v,U32.is_eq(c,102)))
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,a),s),(D.Buf(len,a),c),Item.byte_pair(len,a,s,inside)) :
    P.Edge(R.boolean.st(i,stack,U32.is_eq(e,U32.add(s,1)),_),len,a,cut,stack,U32.to_nat(i))
  boolean(ok,v,i,len,a,cut,stack,h)

def line(kind: Line.Line,+s: U32,+e: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<U32.add(e,2),len,cut>,inside: N.lt(U32.to_nat(s),U32.to_nat(len))) ->
    P.Edge(R.item(Line.tag(kind),s,e,D.Buf(len,a),stack),len,a,cut,stack,U32.to_nat(U32.add(e,2))):
  match kind:
    case Line.SimpleLine{}: text(0,s,e,U32.add(e,2),len,a,cut,stack,h)
    case Line.ErrorLine{}: text(1,s,e,U32.add(e,2),len,a,cut,stack,h)
    case Line.DoubleLine{}: text(2,s,e,U32.add(e,2),len,a,cut,stack,h)
    case Line.BigNumLine{}: text(3,s,e,U32.add(e,2),len,a,cut,stack,h)
    case Line.IntegerLine{}: int(s,e,U32.add(e,2),len,a,cut,stack,h)
    case Line.NullLine{}: null(U32.is_eq(s,e),U32.add(e,2),len,a,cut,stack,h)
    case Line.BooleanLine{}: bool_item(s,e,U32.add(e,2),len,a,cut,stack,h,inside)
    case Line.ArrayLine{}: aggregate(0,s,e,U32.add(e,2),len,a,cut,stack,h)
    case Line.MapLine{}: aggregate(1,s,e,U32.add(e,2),len,a,cut,stack,h)
    case Line.SetLine{}: aggregate(2,s,e,U32.add(e,2),len,a,cut,stack,h)
    case Line.AttrLine{}: aggregate(3,s,e,U32.add(e,2),len,a,cut,stack,h)
    case Line.PushLine{}: aggregate(4,s,e,U32.add(e,2),len,a,cut,stack,h)

def item(tag: Tag.Tag,+s: U32,+e: U32,+len: U32,+a: Tree.Tree<U32>,+cut: U32,stack: List<&1,R.Frame>,
    h: Step.Cursor<U32.add(e,2),len,cut>,inside: N.lt(U32.to_nat(s),U32.to_nat(len))) ->
    P.Edge(R.item(Tag.code(tag),s,e,D.Buf(len,a),stack),len,a,cut,stack,U32.to_nat(U32.add(e,2))):
  match tag:
    case Tag.LineTag{kind}: line(kind,s,e,len,a,cut,stack,h,inside)
    case Tag.BlobTag{kind}:
      match kind:
        case Item.BulkKind{}: blob(Item.BulkKind{},s,e,U32.add(e,2),len,a,cut,stack,h)
        case Item.ErrorKind{}: blob(Item.ErrorKind{},s,e,U32.add(e,2),len,a,cut,stack,h)
        case Item.VerbatimKind{}: blob(Item.VerbatimKind{},s,e,U32.add(e,2),len,a,cut,stack,h)
