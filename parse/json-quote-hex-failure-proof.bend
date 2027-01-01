import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-hex-proof.bend as Hex
import ./json-token-proof.bend as Token
import ./json-quote-lookahead-proof.bend as Look
import ./json-quote-string-failure-proof.bend as Fail
import bend-mathlib@0.8.0.0/nat.bend as N

def enough(n: Nat,s: String) -> Bool:
  match n s:
    case 0n _: True{}
    case 1n+k SNil{}: False{}
    case 1n+k SCon{Chr{c},tail}: Bool.and(J.is_hex(c),enough(k,tail))

def false_tail(b: Bool) -> {Bool.and(b,False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def true_tail(b: Bool) -> {Bool.and(b,True{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def short(n: Nat,s: String,bound: N.lt(String.length(s),n)) -> {enough(n,s) == False{} : Bool}:
  match n s:
    case 0n _:
      +k = String.length(s)
      Empty.absurd({True{} == False{} : Bool},N.lt_irrefl(0n)(N.lt_of_le_of_lt(0n,k,0n,N.zero_le(k),bound)))
    case 1n+k SNil{}: {==}
    case 1n+ +k SCon{Chr{+c},+tail}:
      %Equal.sym(Bool,enough(k,tail),False{},short(k,tail,bound)) : {Bool.and(J.is_hex(c),_) == False{} : Bool}
      false_tail(J.is_hex(c))

def four(+a: U32,+b: U32,+c: U32,+d: U32,+s: String) -> {enough(4n,Hex.four(a,b,c,d) ++ s) == Look.hexes(a,b,c,d) : Bool}:
  Equal.cong(Bool,Bool,x => Bool.and(J.is_hex(a),Bool.and(J.is_hex(b),Bool.and(J.is_hex(c),x))),
    Bool.and(J.is_hex(d),True{}),J.is_hex(d),true_tail(J.is_hex(d)))

def bad_syntax(+s: String,reason: Look.BadHex<s>) -> {enough(4n,s) == False{} : Bool}:
  match reason:
    case Look.Incomplete{size}: short(4n,s,size)
    case Look.NonHex{+a,+b,+c,+d,+tail,form,bad}:
      +at = Hex.four(a,b,c,d) ++ tail
      Equal.trans(Bool,enough(4n,s),enough(4n,at),False{},Equal.cong(String,Bool,x => enough(4n,x),s,at,form),
        Equal.trans(Bool,enough(4n,at),Look.hexes(a,b,c,d),False{},four(a,b,c,d,tail),bad))

def digit_bad(+c: U32,+s: String,+o: U32,+n: Nat,test: {J.is_hex(c) == False{} : Bool}) ->
    Fail.Failure<U32,J.hex(P.Cur{SCon{Chr{c},s},o,n})>:
  %Equal.sym(Bool,J.is_hex(c),False{},test) : Fail.Failure<U32,P.map.r(~U32,~U32,~(x => J.hexd(x)),P.satisfy.if(_,c,s,o,n,"hex digit"))>
  Fail.Failed{o,"hex digit",{==}}

def digit(+s: String,+o: U32,+n: Nat,bad: {enough(1n,s) == False{} : Bool}) -> Fail.Failure<U32,J.hex(P.Cur{s,o,n})>:
  match s:
    case SNil{}: Fail.Failed{o,"hex digit",{==}}
    case SCon{Chr{+c},+t}:
      digit_bad(c,t,o,n,Equal.trans(Bool,J.is_hex(c),Bool.and(J.is_hex(c),True{}),False{},
        Equal.sym(Bool,Bool.and(J.is_hex(c),True{}),J.is_hex(c),true_tail(J.is_hex(c))),bad))

def seq_end(~B: Data,~p: P.Cur -> P.Res<B>,+c: P.Cur,+d: P.Cur,+x: U32,
    first: {J.hex(c) == P.Ok{x,d} : P.Res<U32>},last: Fail.Failure<B,p(d)>) -> Fail.Failure<P.Both(U32,B),P.seq(~U32,~B,~J.hex,~p,c)>:
  Fail.Failed{+e,+msg,form} = last
  %Equal.sym(P.Res<U32>,J.hex(c),P.Ok{x,d},first) : Fail.Failure<P.Both(U32,B),P.seq.a(~U32,~B,~p,_)>
  %Equal.sym(P.Res<B>,p(d),P.Err{e,msg},form) : Fail.Failure<P.Both(U32,B),P.seq.b(U32,B,x,_)>
  Fail.Failed{e,msg,{==}}

def seq_case(~B: Data,~p: P.Cur -> P.Res<B>,hit: Bool,+c: U32,+s: String,+o: U32,+n: Nat,+k: Nat,
    test: {J.is_hex(c) == hit : Bool},bad: {Bool.and(hit,enough(k,s)) == False{} : Bool},
    tail: {enough(k,s) == False{} : Bool} -> Fail.Failure<B,p(P.Cur{s,U32.add(o,1),P.dec(n)})>) ->
    Fail.Failure<P.Both(U32,B),P.seq(~U32,~B,~J.hex,~p,P.Cur{SCon{Chr{c},s},o,n})>:
  match hit:
    case False{}: Fail.seq_start(~U32,~B,~p,J.hex(P.Cur{SCon{Chr{c},s},o,n}),digit_bad(c,s,o,n,test))
    case True{}:
      seq_end(~B,~p,P.Cur{SCon{Chr{c},s},o,n},P.Cur{s,U32.add(o,1),P.dec(n)},J.hexd(c),Hex.digit(c,s,o,n,test),tail(bad))

def seq_fail(~B: Data,~p: P.Cur -> P.Res<B>,s: String,+o: U32,+n: Nat,+k: Nat,
    bad: {enough(1n+k,s) == False{} : Bool},tail: @+s: String -> @+o: U32 -> @+n: Nat -> {enough(k,s) == False{} : Bool} -> Fail.Failure<B,p(P.Cur{s,o,n})>) ->
    Fail.Failure<P.Both(U32,B),P.seq(~U32,~B,~J.hex,~p,P.Cur{s,o,n})>:
  match s:
    case SNil{}: Fail.seq_start(~U32,~B,~p,J.hex(P.Cur{SNil{},o,n}),Fail.Failed{o,"hex digit",{==}})
    case SCon{Chr{+c},+t}:
      seq_case(~B,~p,J.is_hex(c),c,t,o,n,k,{==},bad,h => tail(t,U32.add(o,1),P.dec(n),h))

def two(+s: String,+o: U32,+n: Nat,bad: {enough(2n,s) == False{} : Bool}) ->
    Fail.Failure<P.Both(U32,U32),P.seq(~U32,~U32,~J.hex,~J.hex,P.Cur{s,o,n})>:
  seq_fail(~U32,~J.hex,s,o,n,1n,bad,digit)

def three(+s: String,+o: U32,+n: Nat,bad: {enough(3n,s) == False{} : Bool}) ->
    Fail.Failure<P.Both(U32,P.Both(U32,U32)),P.seq(~U32,~P.Both(U32,U32),~J.hex,~(g => P.seq(~U32,~U32,~J.hex,~J.hex,g)),P.Cur{s,o,n})>:
  seq_fail(~P.Both(U32,U32),~(g => P.seq(~U32,~U32,~J.hex,~J.hex,g)),s,o,n,2n,bad,two)

def text_fail(~A: Data,~p: P.Cur -> P.Res<A>,+s: String,+o: U32,+n: Nat,err: Fail.Failure<A,p(P.Cur{s,o,n})>) ->
    Fail.Failure<String,P.text(~A,~p,P.Cur{s,o,n})>:
  Fail.Failed{+e,+msg,form} = err
  %Equal.sym(P.Res<A>,p(P.Cur{s,o,n}),P.Err{e,msg},form) : Fail.Failure<String,P.text.r(A,s,o,_)>
  Fail.Failed{e,msg,{==}}

def body(+s: String,+o: U32,+n: Nat,bad: {enough(4n,s) == False{} : Bool}) -> Fail.Failure<U32,J.hex4(P.Cur{s,o,n})>:
  +t = P.text(~P.Both(U32,P.Both(U32,P.Both(U32,U32))),~(e => P.seq(~U32,~P.Both(U32,P.Both(U32,U32)),~J.hex,
    ~(f => P.seq(~U32,~P.Both(U32,U32),~J.hex,~(g => P.seq(~U32,~U32,~J.hex,~J.hex,g)),f)),e)),P.Cur{s,o,n})
  +bad_r = seq_fail(~P.Both(U32,P.Both(U32,U32)),~(f => P.seq(~U32,~P.Both(U32,U32),~J.hex,~(g => P.seq(~U32,~U32,~J.hex,~J.hex,g)),f)),s,o,n,3n,bad,three)
  +bad_t = text_fail(~P.Both(U32,P.Both(U32,P.Both(U32,U32))),~(e => P.seq(~U32,~P.Both(U32,P.Both(U32,U32)),~J.hex,
    ~(f => P.seq(~U32,~P.Both(U32,U32),~J.hex,~(g => P.seq(~U32,~U32,~J.hex,~J.hex,g)),f)),e)),s,o,n,bad_r)
  Fail.mapped(~String,~U32,~(s => J.hex.val(s,0)),t,bad_t)

def unit(+s: String,+o: U32,+n: Nat,bad: Look.BadHex<s>) -> Fail.Failure<U32,J.esc.u(P.Cur{"\\u" ++ s,o,n})>:
  +j = U32.add(o,2)
  +k = Nat.sub(n,2n)
  %Equal.sym(P.Res<String>,P.lit("\\u",P.Cur{"\\u" ++ s,o,n}),P.Ok{"\\u",P.Cur{s,j,k}},Token.literal("\\u",s,o,n)) :
    Fail.Failure<U32,P.skip.a(~String,~U32,~J.hex4,_)>
  body(s,j,k,bad_syntax(s,bad))
