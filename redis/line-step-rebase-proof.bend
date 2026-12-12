import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./header-dispatch-proof.bend as Tag
import ./head-step-rebase-proof.bend as Head
import ./driver-rebase-proof.bend as Driver
import ./blob-rebase-proof.bend as Compact
import ./blob-prefix-proof.bend as Blob
import ./line-rebase-proof.bend as Line
import ./rebase-byte-proof.bend as Byte
import ./rebase-search-proof.bend as Search
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def le_shift(+x: Nat,+y: Nat,+s: Nat,+t: Nat,+k: Nat,
    at: {x == Nat.add(k,s) : Nat},last: {y == Nat.add(k,t) : Nat},within: N.le(x,y)) ->
    {Cmp.is_le(Nat.cmp(s,t)) == True{} : Bool}:
  +first : N.le(Nat.add(k,s),Nat.add(k,t)) = (
    %at : N.le(_,Nat.add(k,t))
    %last : N.le(x,_)
    within)
  +p = Nat.cmp(Nat.add(k,s),Nat.add(k,t))
  +q = Nat.cmp(s,t)
  Equal.trans(Bool,Cmp.is_le(q),Cmp.is_le(p),True{},
    Equal.cong(Cmp,Bool,Cmp.is_le,q,p,Equal.sym(Cmp,p,q,Byte.cmp_shift(k,s,t))),first)

def next_index(+p: U32,+len: U32,inside: N.lt(U32.to_nat(p),U32.to_nat(len))) ->
    N.le(U32.to_nat(p),U32.to_nat(U32.add(p,1))):
  +x = U32.to_nat(p)
  +eq = L.u32_add_nat(p,1,Driver.below_word(Nat.add(x,U32.to_nat(1)),len,Line.one_room(p,len,inside)))
  %Equal.sym(Nat,U32.to_nat(U32.add(p,1)),Nat.add(x,U32.to_nat(1)),eq) : N.le(x,_)
  N.le_add_right(x,U32.to_nat(1))

def line(+t: U32,+p: U32,+s: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,-stack: List<&1,R.Frame>,+env: Compact.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},+in_pos: N.le(U32.to_nat(cut),U32.to_nat(p)),width: N.lt(2n,limit),
    +ia: N.lt(U32.to_nat(p),U32.to_nat(old)),+before: N.le(U32.to_nat(U32.add(p,1)),U32.to_nat(s)),
    known: {R.known(t) == True{} : Bool}) ->
    {Driver.buffer_shift(D.Buf(len,b),R.head.eol(t,p,stack,Bytes.find.from(D.Buf(old,a),"\r\n",s)),cut) ==
      R.head.eol(t,U32.sub(p,cut),stack,Bytes.find.from(D.Buf(len,b),"\r\n",U32.sub(s,cut))) : Bytes.Bytes & R.St}:
  Compact.Compacted{ca,cb,sa,sb,fits,content} = env
  +j = U32.sub(p,cut)
  +q = U32.sub(s,cut)
  +k = U32.to_nat(cut)
  +x = U32.add(p,1)
  +y = U32.add(j,1)
  +in_scan = N.le_trans(k,U32.to_nat(x),U32.to_nat(s),N.le_trans(k,U32.to_nat(p),U32.to_nat(x),in_pos,next_index(p,old,ia)),before)
  +at = Equal.sym(Nat,Nat.add(k,U32.to_nat(j)),U32.to_nat(p),Search.offset_sum(p,cut,k,{==},in_pos))
  +scan_at = Equal.sym(Nat,Nat.add(k,U32.to_nat(q)),U32.to_nat(s),Search.offset_sum(s,cut,k,{==},in_scan))
  +length : {U32.to_nat(old) == Nat.add(k,U32.to_nat(len)) : Nat} = (
    %Equal.sym(Nat,k,String.length(prior),prefix) : {U32.to_nat(old) == Nat.add(_,U32.to_nat(len)) : Nat}
    Byte.length_shift(prior,old,a,len,b,limit,Blob.shape(old,a,ca),Blob.shape(len,b,cb),sa,sb,fits,content))
  +same = Head.inside_shift(p,j,old,len,k,at,length)
  +ib = Equal.trans(Bool,Nat.is_lt(U32.to_nat(j),U32.to_nat(len)),Nat.is_lt(U32.to_nat(p),U32.to_nat(old)),True{},
    Equal.sym(Bool,Nat.is_lt(U32.to_nat(p),U32.to_nat(old)),Nat.is_lt(U32.to_nat(j),U32.to_nat(len)),same),ia)
  +next = Compact.advance(p,j,1,old,len,k,at,Line.one_room(p,old,ia),Line.one_room(j,len,ib))
  +shifted_before = le_shift(U32.to_nat(x),U32.to_nat(s),U32.to_nat(y),U32.to_nat(q),k,next,scan_at,before)
  Tag.known_header(t,Tag.view(t),p,s,old,a,len,b,cut,prior,limit,stack,env,prefix,in_pos,in_scan,width,ia,ib,before,shifted_before,known)
