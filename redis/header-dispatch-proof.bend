import Base
import ./pure.bend as R
import ./line-prefix-proof.bend as Line
import ./item-prefix-proof.bend as Item
import ./blob-header-rebase-proof.bend as Blob
import ./head-rebase-proof.bend as Head
import ./blob-rebase-proof.bend as Compact
import ./driver-rebase-proof.bend as Driver
import ./decoder-entry-proof.bend as E
import ./delimiter-proof.bend as D
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

type Tag is Data:
  LineTag{kind: Line.Line}
  BlobTag{kind: Item.BlobKind}

def code(tag: Tag) -> U32:
  match tag:
    case LineTag{kind}: Line.tag(kind)
    case BlobTag{kind}: Line.blob_byte(kind)

type TagView<-t: U32, -ok: Bool> is Type:
  KnownTag{tag: Tag, code: {code(tag) == t : U32}, known: {ok == True{} : Bool}}
  UnknownTag{known: {ok == False{} : Bool}}

def tags() -> List<&2, Tag>:
  [LineTag{Line.SimpleLine{}}, LineTag{Line.ErrorLine{}}, LineTag{Line.IntegerLine{}},
   BlobTag{Item.BulkKind{}}, LineTag{Line.ArrayLine{}}, LineTag{Line.NullLine{}},
   LineTag{Line.BooleanLine{}}, LineTag{Line.DoubleLine{}}, LineTag{Line.BigNumLine{}},
   BlobTag{Item.ErrorKind{}}, BlobTag{Item.VerbatimKind{}}, LineTag{Line.MapLine{}},
   LineTag{Line.SetLine{}}, LineTag{Line.AttrLine{}}, LineTag{Line.PushLine{}}]

def admits(ts: List<&2, Tag>, +t: U32) -> Bool:
  match ts:
    case Nil{}: False{}
    case Con{tag, rest}: Bool.or(U32.is_eq(t, code(tag)), admits(rest, t))

def classify(found: Bool, +t: U32, +tag: Tag, +more: Bool, eq: {U32.is_eq(t, code(tag)) == found : Bool}, tail: TagView<t, more>) ->
    TagView<t, Bool.or(found, more)>:
  match found:
    case False{}: tail
    case True{}:
      +k = code(tag)
      +yes : {Nat.is_eq(U32.to_nat(t), U32.to_nat(k)) == True{} : Bool} = (%L.u32_is_eq_nat(t, k) : {_ == True{} : Bool}; eq)
      KnownTag{tag, L.u32_to_nat_inj(k, t, Equal.sym(Nat, U32.to_nat(t), U32.to_nat(k), N.eq_of_is_eq(U32.to_nat(t), U32.to_nat(k), yes))), {==}}

def search(+ts: List<&2, Tag>, +t: U32) -> TagView<t, admits(ts, t)>:
  match ts:
    case Nil{}: UnknownTag{{==}}
    case Con{+tag, +rest}:
      classify(U32.is_eq(t, code(tag)), t, tag, admits(rest, t), {==}, search(rest, t))

def view(+t: U32) -> TagView<t, R.known(t)>:
  +wire : {admits(tags(), t) == R.known(t) : Bool} = {==}
  %wire : TagView<t, _>
  search(tags(), t)

def header(tag: Tag,+pos: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,env: Compact.Compacted<old,a,len,b,prior,limit>,
    prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    in_pos: N.le(U32.to_nat(cut),U32.to_nat(pos)),in_scan: N.le(U32.to_nat(cut),U32.to_nat(scan)),width: N.lt(2n,limit),
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(U32.sub(pos,cut)),U32.to_nat(len)),
    oa: N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan)),ob: N.le(U32.to_nat(U32.add(U32.sub(pos,cut),1)),U32.to_nat(U32.sub(scan,cut)))) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(code(tag),pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
      R.head.eol(code(tag),U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}:
  match tag:
    case LineTag{+kind}: Head.line(kind,pos,scan,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,oa,ob)
    case BlobTag{+kind}: Blob.header(kind,pos,scan,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,oa,ob)

def known_header(+t: U32,v: TagView<t,R.known(t)>,+pos: U32,+scan: U32,+old: U32,+a: Tree.Tree<U32>,
    +len: U32,+b: Tree.Tree<U32>,+cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,
    env: Compact.Compacted<old,a,len,b,prior,limit>,prefix: {U32.to_nat(cut) == String.length(prior) : Nat},
    in_pos: N.le(U32.to_nat(cut),U32.to_nat(pos)),in_scan: N.le(U32.to_nat(cut),U32.to_nat(scan)),width: N.lt(2n,limit),
    ia: N.lt(U32.to_nat(pos),U32.to_nat(old)),ib: N.lt(U32.to_nat(U32.sub(pos,cut)),U32.to_nat(len)),
    oa: N.le(U32.to_nat(U32.add(pos,1)),U32.to_nat(scan)),ob: N.le(U32.to_nat(U32.add(U32.sub(pos,cut),1)),U32.to_nat(U32.sub(scan,cut))),
    yes: {R.known(t) == True{} : Bool}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(t,pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
      R.head.eol(t,U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}:
  match v:
    case KnownTag{+tag,at,_}:
      %at :
        {Driver.buffer_shift(D.Buf(len,b),R.head.eol(_,pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
          R.head.eol(_,U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St}
      header(tag,pos,scan,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,oa,ob)
    case UnknownTag{no}:
      Empty.absurd(
        {Driver.buffer_shift(D.Buf(len,b),R.head.eol(t,pos,stack,Bytes.find.from(D.Buf(old,a),"\r\n",scan)),cut) ==
          R.head.eol(t,U32.sub(pos,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(scan,cut))) : Bytes.Bytes & R.St},
        E.impossible(Equal.trans(Bool,False{},R.known(t),True{},Equal.sym(Bool,R.known(t),False{},no),yes)))
