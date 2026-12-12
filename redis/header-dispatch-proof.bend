import Base
import ./pure.bend as R
import ./line-prefix-proof.bend as Line
import ./item-prefix-proof.bend as Item
import ./blob-header-rebase-proof.bend as Blob
import ./head-rebase-proof.bend as Head
import ./blob-rebase-proof.bend as Compact
import ./driver-rebase-proof.bend as Driver
import ./delimiter-proof.bend as D
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

type Tag is Data:
  LineTag{kind: Line.Line}
  BlobTag{kind: Item.BlobKind}

def code(tag: Tag) -> U32:
  match tag:
    case LineTag{kind}: Line.tag(kind)
    case BlobTag{kind}: Line.blob_byte(kind)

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
