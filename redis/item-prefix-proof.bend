import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./numeric-prefix-proof.bend as Num
import ./payload-prefix-proof.bend as Payload
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def byte_pair(+len: U32,+t: Tree.Tree<U32>,+i: U32,h: N.lt(U32.to_nat(i),U32.to_nat(len))) ->
    {R.byte(D.Buf(len,t),i) == (D.Buf(len,t),Packed.peek(t,i)) : Bytes.Bytes & U32}:
  +ok = U32.is_lt(i,len)
  +inside : {ok == True{} : Bool} = (%Equal.sym(Bool,ok,Nat.is_lt(U32.to_nat(i),U32.to_nat(len)),L.u32_is_lt_nat(i,len)) : {_ == True{} : Bool}; h)
  %Equal.sym(Bool,ok,True{},inside) :
    {R.byte.of(Bytes.get.if(_,len,Tree.reify(U32,t),i)) == (D.Buf(len,t),Packed.peek(t,i)) : Bytes.Bytes & U32}
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,t),i),(Tree.reify(U32,t),Packed.peek(t,i)),Hub.peek(t,i)) :
    {R.byte.of(Bytes.get.some(len,_)) == (D.Buf(len,t),Packed.peek(t,i)) : Bytes.Bytes & U32}
  {==}

def int_prefix(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+s: U32,+e: U32,+next: U32,-stack: List<&1,R.Frame>,
    same: {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),s,e)) : R.Num}) ->
    {D.replace_buffer(D.Buf(len,b),R.int.st(next,stack,R.num(D.Buf(old,a),s,e))) ==
      R.int.st(next,stack,R.num(D.Buf(len,b),s,e)) : Bytes.Bytes & R.St}:
  +a_num = Num.take_num(R.num(D.Buf(old,a),s,e))
  +b_num = Num.take_num(R.num(D.Buf(len,b),s,e))
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(old,a),s,e),(D.Buf(old,a),a_num),Num.num_pair(old,a,s,e)) :
    {D.replace_buffer(D.Buf(len,b),R.int.st(next,stack,_)) == R.int.st(next,stack,R.num(D.Buf(len,b),s,e)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,b),s,e),(D.Buf(len,b),b_num),Num.num_pair(len,b,s,e)) :
    {D.replace_buffer(D.Buf(len,b),R.int.st(next,stack,(D.Buf(old,a),a_num))) == R.int.st(next,stack,_) : Bytes.Bytes & R.St}
  %same : {R.int.st(next,stack,(D.Buf(len,b),a_num)) == R.int.st(next,stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  {==}

def agg_prefix(+kind: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+s: U32,+e: U32,+next: U32,-stack: List<&1,R.Frame>,
    same: {Num.take_num(R.num(D.Buf(old,a),s,e)) == Num.take_num(R.num(D.Buf(len,b),s,e)) : R.Num}) ->
    {D.replace_buffer(D.Buf(len,b),R.agg.st(kind,next,stack,R.num(D.Buf(old,a),s,e))) ==
      R.agg.st(kind,next,stack,R.num(D.Buf(len,b),s,e)) : Bytes.Bytes & R.St}:
  +a_num = Num.take_num(R.num(D.Buf(old,a),s,e))
  +b_num = Num.take_num(R.num(D.Buf(len,b),s,e))
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(old,a),s,e),(D.Buf(old,a),a_num),Num.num_pair(old,a,s,e)) :
    {D.replace_buffer(D.Buf(len,b),R.agg.st(kind,next,stack,_)) == R.agg.st(kind,next,stack,R.num(D.Buf(len,b),s,e)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & R.Num,R.num(D.Buf(len,b),s,e),(D.Buf(len,b),b_num),Num.num_pair(len,b,s,e)) :
    {D.replace_buffer(D.Buf(len,b),R.agg.st(kind,next,stack,(D.Buf(old,a),a_num))) == R.agg.st(kind,next,stack,_) : Bytes.Bytes & R.St}
  %same : {R.agg.st(kind,next,stack,(D.Buf(len,b),a_num)) == R.agg.st(kind,next,stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
  {==}

def line_prefix(+kind: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+s: U32,+n: U32,+next: U32,-stack: List<&1,R.Frame>,
    same: {Bytes.snd(Bytes.slice(D.Buf(old,a),s,n)) == Bytes.snd(Bytes.slice(D.Buf(len,b),s,n)) : Bytes.Bytes}) ->
    {D.replace_buffer(D.Buf(len,b),R.line.st(kind,next,stack,Bytes.slice(D.Buf(old,a),s,n))) ==
      R.line.st(kind,next,stack,Bytes.slice(D.Buf(len,b),s,n)) : Bytes.Bytes & R.St}:
  -x = Bytes.snd(Bytes.slice(D.Buf(old,a),s,n))
  -y = Bytes.snd(Bytes.slice(D.Buf(len,b),s,n))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(old,a),s,n),(D.Buf(old,a),x),Payload.slice_pair(s,n,old,a)) :
    {D.replace_buffer(D.Buf(len,b),R.line.st(kind,next,stack,_)) == R.line.st(kind,next,stack,Bytes.slice(D.Buf(len,b),s,n)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,b),s,n),(D.Buf(len,b),y),Payload.slice_pair(s,n,len,b)) :
    {R.line.st(kind,next,stack,(D.Buf(len,b),x)) == R.line.st(kind,next,stack,_) : Bytes.Bytes & R.St}
  Equal.cong(Bytes.Bytes,Bytes.Bytes & R.St,z => R.line.st(kind,next,stack,(D.Buf(len,b),z)),x,y,same)

def blob_done_prefix(+kind: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+s: U32,+n: U32,+next: U32,-stack: List<&1,R.Frame>,
    same: {Bytes.snd(Bytes.slice(D.Buf(old,a),s,n)) == Bytes.snd(Bytes.slice(D.Buf(len,b),s,n)) : Bytes.Bytes}) ->
    {D.replace_buffer(D.Buf(len,b),R.blob.done(kind,next,stack,Bytes.slice(D.Buf(old,a),s,n))) ==
      R.blob.done(kind,next,stack,Bytes.slice(D.Buf(len,b),s,n)) : Bytes.Bytes & R.St}:
  -x = Bytes.snd(Bytes.slice(D.Buf(old,a),s,n))
  -y = Bytes.snd(Bytes.slice(D.Buf(len,b),s,n))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(old,a),s,n),(D.Buf(old,a),x),Payload.slice_pair(s,n,old,a)) :
    {D.replace_buffer(D.Buf(len,b),R.blob.done(kind,next,stack,_)) == R.blob.done(kind,next,stack,Bytes.slice(D.Buf(len,b),s,n)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,b),s,n),(D.Buf(len,b),y),Payload.slice_pair(s,n,len,b)) :
    {R.blob.done(kind,next,stack,(D.Buf(len,b),x)) == R.blob.done(kind,next,stack,_) : Bytes.Bytes & R.St}
  Equal.cong(Bytes.Bytes,Bytes.Bytes & R.St,z => R.blob.done(kind,next,stack,(D.Buf(len,b),z)),x,y,same)
