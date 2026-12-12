import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-forest-proof.bend as Walk
import ./decode-wire-count-proof.bend as Count
import ./decode-wire-number-proof.bend as Num
import ./decode-wire-aggregate-proof.bend as Agg
import ./decode-wire-aggregate-path-proof.bend as AP
import ./decimal-negate-proof.bend as Word
import ./decimal-parse-proof.bend as Parse
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def reend(+len: U32,+a: Tree.Tree<U32>,+prefix: String,+p: String,+q: String,+stack: Walk.Saved,-v: R.Val,eq: {p == q : String},
    step: Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),(D.Buf(len,a),R.SDone{v,C.pos(p),Walk.runtime(stack)}))) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),(D.Buf(len,a),R.SDone{v,C.pos(q),Walk.runtime(stack)})):
  %eq : Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),(D.Buf(len,a),R.SDone{v,C.pos(_),Walk.runtime(stack)}))
  step

def threshold(+k: U32,+b: Nat,+cap: Nat,+top: Nat,d: Num.Decimal<k,b,cap,top>) -> {U32.to_nat(2147483648) == top : Nat}:
  Num.Decimal{bits,radix,pos,top_word} = d
  top_word

def word(+k: U32,+b: Nat,+cap: Nat,+top: Nat,d: Num.Decimal<k,b,cap,top>) -> Word.WordWidth<cap>:
  Num.Decimal{bits,radix,pos,top_word} = d
  Word.WordWidth{Parse.cap_of(k,b,cap,radix)}

def agg(+kind: Agg.Shape,+xs: List<&2,V.V>,+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,
    +k: U32,+b: Nat,+cap: Nat,+top: Nat,+env: C.Buffer<len,a,limit>,+decimal: Num.Decimal<k,b,cap,top>,+stack: Walk.Saved,
    +small: W.Count(Agg.kind(kind),xs),parity: Agg.Parity(kind,W.count(xs)),
    +split: {prefix ++ SCon{Chr{Agg.tag(kind)},AP.header_text(kind,xs) ++ ("\r\n" ++ (W.wire(xs) ++ tail))} == B.Text(len,a) : String},
    children: Walk.Paths(xs,AP.after(prefix,kind,xs),len,a)) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.kind.val(Agg.kind(kind),V.unpack(xs)),C.pos(AP.after(prefix,kind,xs) ++ W.wire(xs)),Walk.runtime(stack)})):
  +text = W.wire(xs)
  +length = String.length(text)
  +p = AP.after(prefix,kind,xs)
  +q = AP.header_text(kind,xs)
  +n = R.agg.count(Agg.kind(kind),W.count(xs))
  +bound = C.field_within(p,text,tail,len,a,limit,env,C.frame_union(prefix,Agg.tag(kind),q,text ++ tail,len,a,split))
  +fit = N.le_trans(Count.items(xs),length,U32.to_nat(len),Count.wire_bound(xs),bound)
  AP.path(kind,xs,prefix,len,a,cap,word(k,b,cap,top,decimal),stack,small,parity,fit,
    Num.header(prefix,Agg.tag(kind),n,text ++ tail,len,a,limit,k,b,cap,top,env,decimal,threshold(k,b,cap,top,decimal),small,split),children)
