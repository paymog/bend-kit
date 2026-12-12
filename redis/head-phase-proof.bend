import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./blob-prefix-proof.bend as Blob
import ./item-prefix-proof.bend as Item
import ../bytes/search-proof.bend as Search
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def head_enters(+fuel: Nat,+kind: U32,+pos: U32,+len: U32,+t: Tree.Tree<U32>,-stack: List<&1,R.Frame>,
    inside: N.lt(U32.to_nat(pos),U32.to_nat(len)), seen: {Packed.peek(t,pos) == kind : U32}, known: {R.known(kind) == True{} : Bool}) ->
    {R.run.state(1n+fuel,(D.Buf(len,t),R.SHead{pos,stack})) ==
      R.run.state(1n+fuel,(D.Buf(len,t),R.SLine{kind,pos,U32.add(pos,1),stack})) : Bytes.Bytes & R.St}:
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,t),pos),(D.Buf(len,t),Packed.peek(t,pos)),Item.byte_pair(len,t,pos,inside)) :
    {R.run.state(fuel,R.head(pos,stack,_)) == R.run.state(1n+fuel,(D.Buf(len,t),R.SLine{kind,pos,U32.add(pos,1),stack})) : Bytes.Bytes & R.St}
  %Equal.sym(U32,Packed.peek(t,pos),kind,seen) :
    {R.run.state(fuel,R.head(pos,stack,(D.Buf(len,t),_))) == R.run.state(1n+fuel,(D.Buf(len,t),R.SLine{kind,pos,U32.add(pos,1),stack})) : Bytes.Bytes & R.St}
  %Equal.sym(Bool,R.known(kind),True{},known) :
    {R.run.state(fuel,R.head.known(_,kind,pos,stack,D.Buf(len,t))) == R.run.state(1n+fuel,(D.Buf(len,t),R.SLine{kind,pos,U32.add(pos,1),stack})) : Bytes.Bytes & R.St}
  {==}

def parked(+fuel: Nat,+kind: U32,+pos: U32,+old: U32,+a: Tree.Tree<U32>,-stack: List<&1,R.Frame>,
    inside: N.lt(U32.to_nat(pos),U32.to_nat(old)), seen: {Packed.peek(a,pos) == kind : U32}, known: {R.known(kind) == True{} : Bool},
    miss: {Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",U32.add(pos,1))) == None{} : Maybe<&2,Nat>}) ->
    {R.run.state(2n+fuel,(D.Buf(old,a),R.SHead{pos,stack})) ==
      R.run.state(1n,R.head.wait(kind,pos,stack,(D.Buf(old,a),old))) : Bytes.Bytes & R.St}:
  +s = U32.add(pos,1)
  %Equal.sym(Bytes.Bytes & R.St,R.run.state(2n+fuel,(D.Buf(old,a),R.SHead{pos,stack})),
    R.run.state(2n+fuel,(D.Buf(old,a),R.SLine{kind,pos,s,stack})),head_enters(1n+fuel,kind,pos,old,a,stack,inside,seen,known)) :
    {_ == R.run.state(1n,R.head.wait(kind,pos,stack,(D.Buf(old,a),old))) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(old,a),"\r\n",s),(D.Buf(old,a),None{}),D.reify_result(old,a,"\r\n",s,None{},miss)) :
    {R.run.state(1n+fuel,R.head.eol(kind,pos,stack,_)) == R.run.state(1n,R.head.wait(kind,pos,stack,(D.Buf(old,a),old))) : Bytes.Bytes & R.St}
  {==}

def from_parked(+fuel: Nat,+old_fuel: Nat,+kind: U32,+pos: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+extra: Nat,+limit: Nat,
    -stack: List<&1,R.Frame>,+env: Blob.Extension<old,a,len,b,tail,limit>, width: N.lt(2n,limit),
    +inside: N.lt(U32.to_nat(pos),U32.to_nat(old)),+seen: {Packed.peek(a,pos) == kind : U32},+known: {R.known(kind) == True{} : Bool},
    more: {String.length(tail) == 1n+extra : Nat},
    +miss: {Search.result(Bytes.find.from(D.Buf(old,a),"\r\n",U32.add(pos,1))) == None{} : Maybe<&2,Nat>}) ->
    {R.run.state(1n+fuel,(D.Buf(len,b),R.SHead{pos,stack})) ==
      R.run.state(1n+fuel,D.replace_buffer(D.Buf(len,b),R.run.state(2n+old_fuel,(D.Buf(old,a),R.SHead{pos,stack})))) : Bytes.Bytes & R.St}:
  Blob.Extension{+ca,+cb,+sa,+sb,+fits,+extends,+joined} = env
  +aa = Blob.shape(old,a,ca)
  +bb = Blob.shape(len,b,cb)
  +i = U32.to_nat(pos)
  +o = U32.to_nat(old)
  +l = U32.to_nat(len)
  +start = U32.add(pos,1)
  +in_new = N.lt_of_lt_of_le(i,o,l,inside,extends)
  +same = Blob.same_peek(pos,old,a,len,b,tail,limit,Blob.Extension{ca,cb,sa,sb,fits,extends,joined},inside)
  +new_kind = Equal.trans(U32,Packed.peek(b,pos),Packed.peek(a,pos),kind,Equal.sym(U32,Packed.peek(a,pos),Packed.peek(b,pos),same),seen)
  %Equal.sym(Bytes.Bytes & R.St,R.run.state(1n+fuel,(D.Buf(len,b),R.SHead{pos,stack})),R.run.state(1n+fuel,(D.Buf(len,b),R.SLine{kind,pos,start,stack})),
    head_enters(fuel,kind,pos,len,b,stack,in_new,new_kind,known)) :
    {_ == R.run.state(1n+fuel,D.replace_buffer(D.Buf(len,b),R.run.state(2n+old_fuel,(D.Buf(old,a),R.SHead{pos,stack})))) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & R.St,R.run.state(2n+old_fuel,(D.Buf(old,a),R.SHead{pos,stack})),
    R.run.state(1n,R.head.wait(kind,pos,stack,(D.Buf(old,a),old))),parked(old_fuel,kind,pos,old,a,stack,inside,seen,known,miss)) :
    {R.run.state(1n+fuel,(D.Buf(len,b),R.SLine{kind,pos,start,stack})) == R.run.state(1n+fuel,D.replace_buffer(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  +positive = N.le_trans(1n,1n+i,o,N.succ_le_succ(0n,i,N.zero_le(i)),N.succ_le_of_lt(i,o,inside))
  D.resume_head_wait(fuel,kind,pos,stack,old,a,len,b,tail,extra,limit,aa,bb,sa,sb,fits,width,positive,joined,more,miss)
