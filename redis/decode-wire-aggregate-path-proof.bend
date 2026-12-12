import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./roundtrip-wire.bend as W
import ./encode-view.bend as V
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-leaf-proof.bend as Leaf
import ./decode-wire-forest-proof.bend as Walk
import ./decode-wire-count-proof.bend as Count
import ./decode-wire-aggregate-proof.bend as Agg
import ./decode-wire-number-proof.bend as Num
import ./decode-wire-num-proof.bend as ReadNum
import ./decimal-negate-proof.bend as Word
import ./decimal-parse-proof.bend as Parse
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def header_text(+kind: Agg.Shape,+items: List<&2,V.V>) -> String:
  U32.show(R.agg.count(Agg.kind(kind),W.count(items)))

def after(+prefix: String,+kind: Agg.Shape,+items: List<&2,V.V>) -> String:
  C.after_line(prefix,Agg.tag(kind),header_text(kind,items))

def open_path(+kind: Agg.Shape,+xs: List<&2,V.V>,+prefix: String,+len: U32,+a: Tree.Tree<U32>,+cap: Nat,+width: Word.WordWidth<cap>,+stack: Walk.Saved,
    small: W.Count(Agg.kind(kind),xs),parity: Agg.Parity(kind,W.count(xs)),fit: N.le(Count.items(xs),U32.to_nat(len)),
    head: Num.NumberLine<prefix,Agg.tag(kind),header_text(kind,xs),len,a,R.Num{False{},0,R.agg.count(Agg.kind(kind),W.count(xs)),True{}}>) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),Walk.recur_state(xs,Agg.kind(kind),C.pos(after(prefix,kind,xs)),Nil{},Walk.runtime(stack)))):
  Num.NumberLine{C.LineWindow{inside,seen,start,size,delim,+stop},parse} = head
  +tag = Agg.tag(kind)
  +k = Agg.kind(kind)
  +n = R.agg.count(k,W.count(xs))
  +digits = header_text(kind,xs)
  +s = C.pos(C.after_tag(prefix,tag))
  +e = C.pos(C.after_body(prefix,tag,digits))
  +j = C.pos(after(prefix,kind,xs))
  -b : Bytes.Bytes = D.Buf(len,a)
  -st : R.St = Walk.recur_state(xs,k,j,Nil{},Walk.runtime(stack))
  -state : Path.Phase = (b,st)
  step : {R.item(tag,s,e,b,Walk.runtime(stack)) == state : Path.Phase} = (
    %Equal.sym(Path.Phase,R.item(tag,s,e,b,Walk.runtime(stack)),R.agg.st(k,U32.add(e,2),Walk.runtime(stack),R.num(b,s,e)),
      Agg.item(kind,s,e,D.Buf(len,a),Walk.runtime(stack))) : {_ == state : Path.Phase}
    %Equal.sym(ReadNum.Digits,R.num(b,s,e),(b,R.Num{False{},0,n,True{}}),parse) : {R.agg.st(k,U32.add(e,2),Walk.runtime(stack),_) == state : Path.Phase}
    %Equal.sym(U32,U32.add(e,2),j,stop) : {R.agg.st(k,_,Walk.runtime(stack),(b,R.Num{False{},0,n,True{}})) == state : Path.Phase}
    Agg.open(kind,xs,j,len,a,cap,width,Walk.runtime(stack),small,parity,fit))
  (1n,Leaf.framed(prefix,tag,digits,len,a,Walk.runtime(stack),state,Agg.known(kind),C.LineWindow{inside,seen,start,size,delim,stop},step))

def path(+kind: Agg.Shape,+xs: List<&2,V.V>,+prefix: String,+len: U32,+a: Tree.Tree<U32>,+cap: Nat,+width: Word.WordWidth<cap>,+stack: Walk.Saved,
    small: W.Count(Agg.kind(kind),xs),parity: Agg.Parity(kind,W.count(xs)),+fit: N.le(Count.items(xs),U32.to_nat(len)),
    head: Num.NumberLine<prefix,Agg.tag(kind),header_text(kind,xs),len,a,R.Num{False{},0,R.agg.count(Agg.kind(kind),W.count(xs)),True{}}>,
    children: Walk.Paths(xs,after(prefix,kind,xs),len,a)) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.kind.val(Agg.kind(kind),V.unpack(xs)),C.pos(after(prefix,kind,xs) ++ W.wire(xs)),Walk.runtime(stack)})):
  +p = after(prefix,kind,xs)
  +k = Agg.kind(kind)
  +j = C.pos(p ++ W.wire(xs))
  -src : Path.Phase = (D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)})
  -sub : Path.Phase = (D.Buf(len,a),Walk.recur_state(xs,k,C.pos(p),Nil{},Walk.runtime(stack)))
  -out : Path.Phase = (D.Buf(len,a),R.SDone{R.kind.val(k,Walk.rolled(xs,Nil{})),j,Walk.runtime(stack)})
  %Walk.values(xs,Nil{}) : Walk.Road(src,(D.Buf(len,a),R.SDone{R.kind.val(k,_),j,Walk.runtime(stack)}))
  Walk.then(src,sub,out,open_path(kind,xs,prefix,len,a,cap,width,stack,small,parity,fit,head),
    Walk.collect(xs,p,len,a,k,Nil{},stack,children,Count.counts(xs,len,fit)))
