import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-leaf-proof.bend as Leaf
import ./decode-wire-forest-proof.bend as Walk
import ./decode-wire-reads-proof.bend as Read
import ./decode-wire-num-proof.bend as Num
import ./decode-wire-header-proof.bend as Head
import ./decode-wire-number-proof.bend as Number
import ./decimal-div10-proof.bend as Radix
import ./decimal-string-proof.bend as S
import ./decimal-width-proof.bend as Width
import ./decimal-parse-proof.bend as Parse
import ./decimal-negate-proof.bend as Neg
import ./decimal-signed-proof.bend as Signed
import ./decimal-signed-render-proof.bend as Render
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def body(negative: Bool,+text: String) -> String:
  match negative:
    case False{}: text
    case True{}: "-" ++ text

def clean(negative: Bool,+text: String,+rank: Nat,chain: S.Chain(text,0n,rank)) -> Line.NoCR(body(negative,text)):
  match negative:
    case False{}: Head.clean(text,0n,rank,chain)
    case True{}: ({==},Head.clean(text,0n,rank,chain))

def positive(+prefix: String,+digits: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+k: U32,+b: Nat,+cap: Nat,+top: Nat,
    +hh: U32,+ll: U32,env0: C.Buffer<len,a,limit>,decimal: Number.Decimal<k,b,cap,top>,
    +joined: {prefix ++ (digits ++ tail) == B.Text(len,a) : String},pos: N.lt(0n,String.length(digits)),size: N.le(String.length(digits),19n),
    chain: S.Chain(digits,0n,Radix.number(cap,hh,ll))) ->
    {R.num(D.Buf(len,a),C.pos(prefix),C.pos(prefix ++ digits)) == (D.Buf(len,a),R.Num{False{},hh,ll,True{}}) : Num.Digits}:
  C.Buffer{+valid,+word_cap,+needle} = env0
  Number.Decimal{bits,+radix,cap_pos,top_word} = decimal
  +env : C.Buffer<len,a,limit> = C.Buffer{valid,word_cap,needle}
  +i = C.pos(prefix)
  +e = C.pos(prefix ++ digits)
  Head.unsigned(digits,len,a,i,e,hh,ll,k,b,cap,bits,radix,cap_pos,Neg.rank_lt(cap,hh,ll,Parse.cap_of(k,b,cap,radix)),
    C.field_width(prefix,digits,tail,len,a,limit,env,joined),pos,size,chain,
    Read.reads(digits,tail,prefix,len,a,i,limit,word_cap,valid,joined,C.offset(prefix,digits ++ tail,len,a,limit,env,joined)))

def has_sign(+i: U32,+e: U32,+len: U32,+a: Tree.Tree<U32>,seen: {P.peek(a,i) == 45 : U32},at: N.lt(U32.to_nat(i),U32.to_nat(e))) ->
    {Bool.and(U32.is_eq(P.peek(a,i),45),U32.is_lt(i,e)) == True{} : Bool}:
  %Equal.sym(U32,P.peek(a,i),45,seen) : {Bool.and(U32.is_eq(_,45),U32.is_lt(i,e)) == True{} : Bool}
  %Equal.sym(Bool,U32.is_lt(i,e),Nat.is_lt(U32.to_nat(i),U32.to_nat(e)),L.u32_is_lt_nat(i,e)) : {_ == True{} : Bool}
  at

def seen_minus(+a: Tree.Tree<U32>,+i: U32,r: P.Reads("-",a,i)) -> {P.peek(a,i) == 45 : U32}:
  (seen,rest) = r
  seen

def read_negative(+prefix: String,+digits: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+k: U32,+b: Nat,+cap: Nat,+top: Nat,
    +hh: U32,+ll: U32,env0: C.Buffer<len,a,limit>,decimal: Number.Decimal<k,b,cap,top>,
    +joined: {prefix ++ (("-" ++ digits) ++ tail) == B.Text(len,a) : String},
    pos: N.lt(0n,String.length(digits)),size: N.le(String.length(digits),19n),chain: S.Chain(digits,0n,Radix.number(cap,hh,ll))) ->
    {R.num(D.Buf(len,a),C.pos(prefix),C.pos(prefix ++ ("-" ++ digits))) == (D.Buf(len,a),R.Num{True{},hh,ll,True{}}) : Num.Digits}:
  C.Buffer{+valid,+word_cap,+needle} = env0
  Number.Decimal{bits,+radix,cap_pos,top_word} = decimal
  +env : C.Buffer<len,a,limit> = C.Buffer{valid,word_cap,needle}
  +i = C.pos(prefix)
  +p = prefix ++ "-"
  +s = C.pos(p)
  +q = prefix ++ ("-" ++ digits)
  +e = C.pos(q)
  +after = C.pos(p ++ digits)
  +rest = digits ++ tail
  +split : {prefix ++ ("-" ++ rest) == B.Text(len,a) : String} = joined
  +part = C.trailing(prefix,"-",rest,len,a,split)
  +start = C.append_position(prefix,"-",rest,len,a,1,limit,env,split,{==})
  +endrep = C.trailing(prefix,"-" ++ digits,tail,len,a,joined)
  +pos0 = C.offset(prefix,"-" ++ rest,len,a,limit,env,split)
  +pos1 = C.offset(p,rest,len,a,limit,env,part)
  +pos2 = C.offset(q,tail,len,a,limit,env,endrep)
  +short : N.lt(U32.to_nat(i),U32.to_nat(e)) = Read.ahead(prefix,45,digits,U32.to_nat(i),U32.to_nat(e),pos0,pos2)
  +end : {after == e : U32} = Equal.cong(String,U32,x => C.pos(x),p ++ digits,q,P.append_assoc(prefix,"-",digits))
  +width0 = C.field_width(p,digits,tail,len,a,limit,env,part)
  +width : {U32.to_nat(U32.sub(e,s)) == String.length(digits) : Nat} = (%end : {U32.to_nat(U32.sub(_,s)) == String.length(digits) : Nat}; width0)
  +sign = has_sign(i,e,len,a,seen_minus(a,i,Read.reads("-",rest,prefix,len,a,i,limit,word_cap,valid,split,pos0)),short)
  Num.sign(len,a,i,e,True{},(D.Buf(len,a),R.Num{True{},hh,ll,True{}}),sign,
    (%Equal.sym(U32,U32.add(i,1),s,start) : {R.num.digits(True{},Tree.reify(U32,a),len,_,e) == (D.Buf(len,a),R.Num{True{},hh,ll,True{}}) : Num.Digits}
      Head.decode_digits(True{},digits,len,a,s,e,hh,ll,k,b,cap,bits,radix,cap_pos,Neg.rank_lt(cap,hh,ll,Parse.cap_of(k,b,cap,radix)),width,pos,size,chain,
        Read.reads(digits,tail,p,len,a,s,limit,word_cap,valid,part,pos1))))

def number(negative: Bool,+prefix: String,+digits: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+k: U32,+b: Nat,+cap: Nat,+top: Nat,
    +hh: U32,+ll: U32,env: C.Buffer<len,a,limit>,decimal: Number.Decimal<k,b,cap,top>,
    joined: {prefix ++ (body(negative,digits) ++ tail) == B.Text(len,a) : String},
    pos: N.lt(0n,String.length(digits)),size: N.le(String.length(digits),19n),chain: S.Chain(digits,0n,Radix.number(cap,hh,ll))) ->
    {R.num(D.Buf(len,a),C.pos(prefix),C.pos(prefix ++ body(negative,digits))) == (D.Buf(len,a),R.Num{negative,hh,ll,True{}}) : Num.Digits}:
  match negative:
    case False{}: positive(prefix,digits,tail,len,a,limit,k,b,cap,top,hh,ll,env,decimal,joined,pos,size,chain)
    case True{}: read_negative(prefix,digits,tail,len,a,limit,k,b,cap,top,hh,ll,env,decimal,joined,pos,size,chain)

def item_after(+negative: Bool,+prefix: String,+digits: String,+len: U32,+a: Tree.Tree<U32>,+hh: U32,+ll: U32,+stack: Walk.Saved,-v: R.Val,
    window: C.LineWindow<prefix,58,body(negative,digits),len,a>,
    got: {R.num(D.Buf(len,a),C.pos(C.after_tag(prefix,58)),C.pos(C.after_body(prefix,58,body(negative,digits)))) == (D.Buf(len,a),R.Num{negative,hh,ll,True{}}) : Num.Digits},
    value: {R.int.of(R.Num{negative,hh,ll,True{}}) == Some{v} : Maybe<&1,R.Val>}) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{v,C.pos(C.after_line(prefix,58,body(negative,digits))),Walk.runtime(stack)})):
  C.LineWindow{inside,seen,start,width,delim,+stop} = window
  +text = body(negative,digits)
  +s = C.pos(C.after_tag(prefix,58))
  +e = C.pos(C.after_body(prefix,58,text))
  +j = C.pos(C.after_line(prefix,58,text))
  -b : Bytes.Bytes = D.Buf(len,a)
  -frames : List<&1,R.Frame> = Walk.runtime(stack)
  -out : Path.Phase = (b,R.SDone{v,j,frames})
  parsed : {R.item(58,s,e,b,frames) == out : Path.Phase} = (
    %Equal.sym(Num.Digits,R.num(b,s,e),(b,R.Num{negative,hh,ll,True{}}),got) : {R.int.st(U32.add(e,2),frames,_) == out : Path.Phase}
    %Equal.sym(U32,U32.add(e,2),j,stop) : {R.int.st(_,frames,(b,R.Num{negative,hh,ll,True{}})) == out : Path.Phase}
    %Equal.sym(Maybe<&1,R.Val>,R.int.of(R.Num{negative,hh,ll,True{}}),Some{v},value) : {(b,R.int.done(_,j,frames)) == out : Path.Phase}
    {==})
  (1n,Leaf.framed(prefix,58,text,len,a,Walk.runtime(stack),out,{==},C.LineWindow{inside,seen,start,width,delim,stop},parsed))

def finish(+sign: Bool,+h: U32,+l: U32,+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,
    +limit: Nat,+k: U32,+b: Nat,+cap: Nat,+top: Nat,+env: C.Buffer<len,a,limit>,+decimal: Number.Decimal<k,b,cap,top>,+stack: Walk.Saved,
    +joined: {prefix ++ SCon{Chr{58},body(sign,Render.digits(sign,h,l)) ++ ("\r\n" ++ tail)} == B.Text(len,a) : String},
    packet: S.Chain(Render.digits(sign,h,l),0n,Radix.number(cap,Neg.n_hi(Render.magnitude(sign,h,l)),Neg.n_lo(Render.magnitude(sign,h,l)))) &
      N.le(String.length(Render.digits(sign,h,l)),19n),
    value: {R.int.of(R.Num{sign,Neg.n_hi(Render.magnitude(sign,h,l)),Neg.n_lo(Render.magnitude(sign,h,l)),True{}}) == Some{R.Int{h,l}} : Maybe<&1,R.Val>}) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.Int{h,l},C.pos(C.after_line(prefix,58,body(sign,Render.digits(sign,h,l)))),Walk.runtime(stack)})):
  (c,w) = packet
  +hh = Neg.n_hi(Render.magnitude(sign,h,l))
  +ll = Neg.n_lo(Render.magnitude(sign,h,l))
  +chain : S.Chain(Render.digits(sign,h,l),0n,Radix.number(cap,hh,ll)) = c
  +digits = Render.digits(sign,h,l)
  +text = body(sign,digits)
  +pref = C.after_tag(prefix,58)
  +rest = "\r\n" ++ tail
  item_after(sign,prefix,digits,len,a,hh,ll,stack,R.Int{h,l},
    C.observe(prefix,58,text,tail,len,a,limit,env,joined,clean(sign,digits,Radix.number(cap,hh,ll),chain)),
    number(sign,pref,digits,rest,len,a,limit,k,b,cap,top,hh,ll,env,decimal,C.body_split(prefix,58,text,tail,len,a,joined),
      Width.shown_nonempty(hh,ll),w,chain),value)

def body_select(neg: Bool,+s: String) -> {Bool.pick(String,neg,"-" ++ s,s) == body(neg,s) : String}:
  match neg:
    case True{}: {==}
    case False{}: {==}

def integer(+h: U32,+l: U32,+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+k: U32,+b: Nat,+cap: Nat,+top: Nat,
    env: C.Buffer<len,a,limit>,decimal0: Number.Decimal<k,b,cap,top>,+stack: Walk.Saved,
    joined: {prefix ++ SCon{Chr{58},R.i64.show(h,l) ++ ("\r\n" ++ tail)} == B.Text(len,a) : String}) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.Int{h,l},C.pos(C.after_line(prefix,58,R.i64.show(h,l))),Walk.runtime(stack)})):
  Number.Decimal{+bits,+radix,+pos,+top_word} = decimal0
  +decimal : Number.Decimal<k,b,cap,top> = Number.Decimal{bits,radix,pos,top_word}
  +s = U32.is_le(2147483648,h)
  +hh = Neg.n_hi(Render.magnitude(s,h,l))
  +ll = Neg.n_lo(Render.magnitude(s,h,l))
  +txt = Render.digits(s,h,l)
  +width : Neg.WordWidth<cap> = Neg.WordWidth{Parse.cap_of(k,b,cap,radix)}
  +lim = Render.bound(s,h,l,top,cap,top_word,width,pos,{==})
  +eq : {R.i64.show(h,l) == body(s,txt) : String} =
    Equal.trans(String,R.i64.show(h,l),Bool.pick(String,s,"-" ++ txt,txt),body(s,txt),Render.signed_text(s,h,l,{==}),body_select(s,txt))
  %Equal.sym(String,R.i64.show(h,l),body(s,txt),eq) : Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
    (D.Buf(len,a),R.SDone{R.Int{h,l},C.pos(C.after_line(prefix,58,_)),Walk.runtime(stack)}))
  finish(s,h,l,prefix,tail,len,a,limit,k,b,cap,top,env,decimal,stack,
    (%eq : {prefix ++ SCon{Chr{58},_ ++ ("\r\n" ++ tail)} == B.Text(len,a) : String}; joined),
    Render.render(hh,ll,k,b,cap,top,bits,radix,pos,top_word,lim),Render.into_int(s,h,l,cap,top,top_word,width,pos,lim,{==}))
