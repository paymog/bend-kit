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

def boolean_prefix(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+s: U32,+next: U32,+one: Bool,-stack: List<&1,R.Frame>,
    inside_a: N.lt(U32.to_nat(s),U32.to_nat(old)), inside_b: N.lt(U32.to_nat(s),U32.to_nat(len)),
    same: {Packed.peek(a,s) == Packed.peek(b,s) : U32}) ->
    {D.replace_buffer(D.Buf(len,b),R.boolean.st(next,stack,one,R.byte(D.Buf(old,a),s))) ==
      R.boolean.st(next,stack,one,R.byte(D.Buf(len,b),s)) : Bytes.Bytes & R.St}:
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(old,a),s),(D.Buf(old,a),Packed.peek(a,s)),byte_pair(old,a,s,inside_a)) :
    {D.replace_buffer(D.Buf(len,b),R.boolean.st(next,stack,one,_)) == R.boolean.st(next,stack,one,R.byte(D.Buf(len,b),s)) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,b),s),(D.Buf(len,b),Packed.peek(b,s)),byte_pair(len,b,s,inside_b)) :
    {R.boolean.st(next,stack,one,(D.Buf(len,b),Packed.peek(a,s))) == R.boolean.st(next,stack,one,_) : Bytes.Bytes & R.St}
  Equal.cong(U32,Bytes.Bytes & R.St,c => R.boolean.st(next,stack,one,(D.Buf(len,b),c)),Packed.peek(a,s),Packed.peek(b,s),same)

def verb_parts(+len: U32,+t: Tree.Tree<U32>,+n: U32,+i: U32,-stack: List<&1,R.Frame>) ->
    {R.verb.fmt(n,i,stack,Bytes.slice(D.Buf(len,t),i,3)) ==
      (D.Buf(len,t),R.SDone{R.Verbatim{Bytes.snd(Bytes.slice(D.Buf(len,t),i,3)),
          Bytes.snd(Bytes.slice(D.Buf(len,t),U32.add(i,4),U32.sub(n,4)))},U32.add(U32.add(i,n),2),stack}) : Bytes.Bytes & R.St}:
  -b = D.Buf(len,t)
  -head = Bytes.slice(b,i,3)
  +j = U32.add(i,4)
  +k = U32.sub(n,4)
  +end = U32.add(U32.add(i,n),2)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,head,(b,Bytes.snd(head)),Payload.slice_pair(i,3,len,t)) :
    {R.verb.fmt(n,i,stack,_) == (b,R.SDone{R.Verbatim{Bytes.snd(head),Bytes.snd(Bytes.slice(b,j,k))},end,stack}) : Bytes.Bytes & R.St}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(b,j,k),(b,Bytes.snd(Bytes.slice(b,j,k))),Payload.slice_pair(j,k,len,t)) :
    {R.verb.text(Bytes.snd(head),end,stack,_) == (b,R.SDone{R.Verbatim{Bytes.snd(head),Bytes.snd(Bytes.slice(b,j,k))},end,stack}) : Bytes.Bytes & R.St}
  {==}

def verb_prefix(ok: Bool,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+n: U32,+i: U32,-stack: List<&1,R.Frame>,
    format: {Bytes.snd(Bytes.slice(D.Buf(old,a),i,3)) == Bytes.snd(Bytes.slice(D.Buf(len,b),i,3)) : Bytes.Bytes},
    body: {Bytes.snd(Bytes.slice(D.Buf(old,a),U32.add(i,4),U32.sub(n,4))) ==
      Bytes.snd(Bytes.slice(D.Buf(len,b),U32.add(i,4),U32.sub(n,4))) : Bytes.Bytes}) ->
    {D.replace_buffer(D.Buf(len,b),R.verb.ok(ok,n,i,stack,D.Buf(old,a))) ==
      R.verb.ok(ok,n,i,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match ok:
    case False{}: {==}
    case True{}:
      +j = U32.add(i,4)
      +k = U32.sub(n,4)
      +end = U32.add(U32.add(i,n),2)
      -f = Bytes.snd(Bytes.slice(D.Buf(old,a),i,3))
      -g = Bytes.snd(Bytes.slice(D.Buf(len,b),i,3))
      -x = Bytes.snd(Bytes.slice(D.Buf(old,a),j,k))
      -y = Bytes.snd(Bytes.slice(D.Buf(len,b),j,k))
      %Equal.sym(Bytes.Bytes & R.St,R.verb.fmt(n,i,stack,Bytes.slice(D.Buf(old,a),i,3)),
        (D.Buf(old,a),R.SDone{R.Verbatim{f,x},end,stack}),verb_parts(old,a,n,i,stack)) :
        {D.replace_buffer(D.Buf(len,b),_) == R.verb.fmt(n,i,stack,Bytes.slice(D.Buf(len,b),i,3)) : Bytes.Bytes & R.St}
      %Equal.sym(Bytes.Bytes & R.St,R.verb.fmt(n,i,stack,Bytes.slice(D.Buf(len,b),i,3)),
        (D.Buf(len,b),R.SDone{R.Verbatim{g,y},end,stack}),verb_parts(len,b,n,i,stack)) :
        {(D.Buf(len,b),R.SDone{R.Verbatim{f,x},end,stack}) == _ : Bytes.Bytes & R.St}
      %format : {(D.Buf(len,b),R.SDone{R.Verbatim{f,x},end,stack}) == (D.Buf(len,b),R.SDone{R.Verbatim{_,y},end,stack}) : Bytes.Bytes & R.St}
      %body : {(D.Buf(len,b),R.SDone{R.Verbatim{f,x},end,stack}) == (D.Buf(len,b),R.SDone{R.Verbatim{f,_},end,stack}) : Bytes.Bytes & R.St}
      {==}

def same_payload(+i: U32,+n: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>) -> Type:
  {Bytes.snd(Bytes.slice(D.Buf(old,a),i,n)) == Bytes.snd(Bytes.slice(D.Buf(len,b),i,n)) : Bytes.Bytes}

def verb_evidence(ok: Bool,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>) -> Type:
  match ok:
    case False{}: Unit
    case True{}:
      +p = U32.add(i,3)
      N.lt(U32.to_nat(p),U32.to_nat(old)) & N.lt(U32.to_nat(p),U32.to_nat(len)) &
        {Packed.peek(a,p) == Packed.peek(b,p) : U32} &
        same_payload(i,3,old,a,len,b) &
        same_payload(U32.add(i,4),U32.sub(n,4),old,a,len,b)

def verb_ready(ok: Bool,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,-stack: List<&1,R.Frame>,
    observations: verb_evidence(ok,n,i,old,a,len,b)) ->
    {D.replace_buffer(D.Buf(len,b),R.verb.len(ok,n,i,stack,D.Buf(old,a))) ==
      R.verb.len(ok,n,i,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match ok:
    case False{}: {==}
    case True{}:
      (in_a,in_b,colon,fmt,body) = observations
      +p = U32.add(i,3)
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(old,a),p),(D.Buf(old,a),Packed.peek(a,p)),byte_pair(old,a,p,in_a)) :
        {D.replace_buffer(D.Buf(len,b),R.verb.colon(n,i,stack,_)) == R.verb.colon(n,i,stack,R.byte(D.Buf(len,b),p)) : Bytes.Bytes & R.St}
      %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,b),p),(D.Buf(len,b),Packed.peek(b,p)),byte_pair(len,b,p,in_b)) :
        {D.replace_buffer(D.Buf(len,b),R.verb.colon(n,i,stack,(D.Buf(old,a),Packed.peek(a,p)))) == R.verb.colon(n,i,stack,_) : Bytes.Bytes & R.St}
      %colon : {D.replace_buffer(D.Buf(len,b),R.verb.colon(n,i,stack,(D.Buf(old,a),Packed.peek(a,p)))) ==
        R.verb.colon(n,i,stack,(D.Buf(len,b),_)) : Bytes.Bytes & R.St}
      verb_prefix(U32.is_eq(Packed.peek(a,p),58),old,a,len,b,n,i,stack,fmt,body)

type BlobKind is Data:
  BulkKind{}
  ErrorKind{}
  VerbatimKind{}

def blob_tag(kind: BlobKind) -> U32:
  match kind:
    case BulkKind{}: 0
    case ErrorKind{}: 1
    case VerbatimKind{}: 2

def blob_evidence(kind: BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>) -> Type:
  match kind:
    case BulkKind{}: same_payload(i,n,old,a,len,b)
    case ErrorKind{}: same_payload(i,n,old,a,len,b)
    case VerbatimKind{}: verb_evidence(U32.is_le(4,n),n,i,old,a,len,b)

def blob_value(kind: BlobKind,+n: U32,+i: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,-stack: List<&1,R.Frame>,
    observations: blob_evidence(kind,n,i,old,a,len,b)) ->
    {D.replace_buffer(D.Buf(len,b),R.blob.val(blob_tag(kind),n,i,stack,D.Buf(old,a))) ==
      R.blob.val(blob_tag(kind),n,i,stack,D.Buf(len,b)) : Bytes.Bytes & R.St}:
  match kind:
    case BulkKind{}: blob_done_prefix(0,old,a,len,b,i,n,U32.add(U32.add(i,n),2),stack,observations)
    case ErrorKind{}: blob_done_prefix(1,old,a,len,b,i,n,U32.add(U32.add(i,n),2),stack,observations)
    case VerbatimKind{}: verb_ready(U32.is_le(4,n),n,i,old,a,len,b,stack,observations)
