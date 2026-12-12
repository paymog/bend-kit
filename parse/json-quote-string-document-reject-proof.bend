import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-leaf-proof.bend as Leaf
import ./json-value-miss-proof.bend as Miss
import ./json-number-minus-document-proof.bend as Minus
import ./json-number-string-proof.bend as Text
import ./json-root-proof.bend as Root
import ./json-token-proof.bend as Token
import ./json-whitespace-proof.bend as Space
import ./json-quote-string-failure-proof.bend as Fail
import ./json-quote-string-reject-proof.bend as Reject
import ./json-quote-recognize-proof.bend as Read
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def leaf(+s: String,+o: U32,+n: Nat,bad: Fail.Failure<String,J.str(P.Cur{SCon{Chr{34},s},o,n})>) ->
    Minus.Failed<J.Val,J.leaf(P.Cur{SCon{Chr{34},s},o,n})>:
  Fail.Failed{at,why,eq} = bad
  +c : P.Cur = P.Cur{SCon{Chr{34},s},o,n}
  Minus.leaf(c,o,at,why,o,Space.num_want(),Leaf.miss(110,"ull",34,s,o,n,{==}),
    Leaf.miss(116,"rue",34,s,o,n,{==}),Leaf.miss(102,"alse",34,s,o,n,{==}),eq,Miss.number_miss(34,s,o,n,{==},{==},{==}))

def after_leaf(+src: String,+w: String,+s: String,+o: U32,+n: Nat,
    white: {J.ws(P.start(src)) == P.Ok{w,P.Cur{SCon{Chr{34},s},o,n}} : P.Res<String>},
    failure: Minus.Failed<J.Val,J.leaf(P.Cur{SCon{Chr{34},s},o,n})>) -> {J.parse(src) == None{} : Maybe<&2,J.Val>}:
  +c : P.Cur = P.Cur{SCon{Chr{34},s},o,n}
  Minus.finish(src,Minus.open_at(P.start(src),w,c,o,white,Leaf.arr_miss(34,s,o,n,{==}),Leaf.obj_miss(34,s,o,n,{==}),failure))

def string(+w: String,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),white: Token.All(~J.is_ws,w),
    fit: N.lt(String.length(w ++ SCon{Chr{34},s}),lim),path: Read.BadPath<s>) ->
    {J.parse(w ++ SCon{Chr{34},s}) == None{} : Maybe<&2,J.Val>}:
  +raw : String = SCon{Chr{34},s}
  +src = w ++ raw
  +n = String.length(src)
  +d = Token.advance(w,raw,0,n)
  +o = P.off(d)
  +k = P.fuel(d)
  +placed = Text.place(raw,d)
  +ws = Equal.trans(P.Res<String>,J.ws(P.start(src)),P.Ok{w,d},P.Ok{w,placed},Token.scan(~J.is_ws,w,raw,0,n,white,{==}),
    Equal.cong(P.Cur,P.Res<String>,p => P.Ok{w,p},d,placed,Text.at_tail(w,raw,0,n)))
  +post = Text.fit_after(w,raw,0,n,lim,cap,fit)
  +j = U32.add(o,1)
  +len = String.length(s)
  +room : N.lt(Nat.add(len,U32.to_nat(j)),lim) = (%N.add_comm(U32.to_nat(j),len) : N.lt(_,lim); Text.tail_room(o,len,lim,cap,post))
  after_leaf(src,w,s,o,k,ws,leaf(s,o,k,Reject.quoted(s,o,k,lim,cap,room,path)))
