import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./roundtrip-wire.bend as W
import ./decimal-div10-proof.bend as Radix
import ./decimal-parse-proof.bend as Parse
import ./decimal-negate-proof.bend as Neg
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-num-proof.bend as Num
import ./decode-wire-header-proof.bend as Header
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-reads-proof.bend as Read
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Decimal<-k: U32,-b: Nat,-cap: Nat,-top: Nat> is Data:
  Decimal{bits: {k == 16 : U32},radix: Radix.Radix<k,b,cap>,pos: N.lt(0n,cap),top_word: {U32.to_nat(2147483648) == top : Nat}}

type NumberLine<-prefix: String,-tag: U32,-digits: String,-len: U32,-a: Tree.Tree<U32>,-num: R.Num> is Data:
  NumberLine{line: C.LineWindow<prefix,tag,digits,len,a>,
    number: {R.num(D.Buf(len,a),C.pos(C.after_tag(prefix,tag)),C.pos(C.after_body(prefix,tag,digits))) == (D.Buf(len,a),num) : Num.Digits}}

def observed_header(+prefix: String,+tag: U32,+n: U32,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+k: U32,+b: Nat,+cap: Nat,+top: Nat,
    env0: C.Buffer<len,a,limit>,decimal: Decimal<k,b,cap,top>,+small: W.Header(n),
    +split: {prefix ++ SCon{Chr{tag},U32.show(n) ++ ("\r\n" ++ tail)} == B.Text(len,a) : String},
    window: C.LineWindow<prefix,tag,U32.show(n),len,a>) -> NumberLine<prefix,tag,U32.show(n),len,a,R.Num{False{},0,n,True{}}>:
  C.Buffer{+valid,+word_cap,+needle} = env0
  Decimal{bits,+radix,pos,top_word} = decimal
  C.LineWindow{inside,byte,start,+size,delim,stop} = window
  +env : C.Buffer<len,a,limit> = C.Buffer{valid,word_cap,needle}
  +text = U32.show(n)
  +p = C.after_tag(prefix,tag)
  +s = C.pos(p)
  +e = C.pos(C.after_body(prefix,tag,text))
  +rest = "\r\n" ++ tail
  +body = C.body_split(prefix,tag,text,tail,len,a,split)
  NumberLine{C.LineWindow{inside,byte,start,size,delim,stop},
    Header.header(n,len,a,s,e,k,b,cap,top,bits,radix,pos,Neg.rank_lt(cap,0,n,Parse.cap_of(k,b,cap,radix)),top_word,small,size,
      Read.reads(text,rest,p,len,a,s,limit,word_cap,valid,body,C.offset(p,text ++ rest,len,a,limit,env,body)))}

def header(+prefix: String,+tag: U32,+n: U32,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+k: U32,+b: Nat,+cap: Nat,+top: Nat,
    +env: C.Buffer<len,a,limit>,decimal: Decimal<k,b,cap,top>,+probe: {U32.to_nat(2147483648) == top : Nat},+small: W.Header(n),
    +split: {prefix ++ SCon{Chr{tag},U32.show(n) ++ ("\r\n" ++ tail)} == B.Text(len,a) : String}) -> NumberLine<prefix,tag,U32.show(n),len,a,R.Num{False{},0,n,True{}}>:
  observed_header(prefix,tag,n,tail,len,a,limit,k,b,cap,top,env,decimal,small,split,
    C.observe(prefix,tag,U32.show(n),tail,len,a,limit,env,split,Header.clean(U32.show(n),0n,U32.to_nat(n),Header.header_chain(n,top,probe,small))))
