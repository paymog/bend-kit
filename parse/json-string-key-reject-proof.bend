import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-container-proof.bend as Cur
import ./json-token-proof.bend as Token
import ./json-quoted-prefix-proof.bend as Quote
import ./json-string-key-prefix-proof.bend as Key
import ./json-container-punctuation-proof.bend as Punct
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-string-failure-proof.bend as Fail
import ./json-quote-string-reject-proof.bend as Reject
import ./json-string-wrapper-proof.bend as Wrap
import ./json-number-string-proof.bend as Bound
import ./json-string-grammar-proof.bend as G
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def without_string(+c: P.Cur,+d: P.Cur,+p: String,white: {J.ws(c) == P.Ok{p,d} : P.Res<String>},
    fail: Fail.Failure<String,J.str(d)>) -> Fail.Failure<String,J.key(c)>:
  Fail.Failed{+o,+msg,eq} = fail
  Fail.Failed{o,msg,
    (%Equal.sym(P.Res<String>,J.ws(c),P.Ok{p,d},white) :
      {P.skip.a(~String,~String,~(d => P.left(~String,~U32,~J.str,~(e => J.tok(58,e)),d)),_) == P.Err{o,msg} : P.Res<String>}
     %Equal.sym(P.Res<String>,J.str(d),P.Err{o,msg},eq) :
      {P.keep.a(~String,~U32,~(e => J.tok(58,e)),_) == P.Err{o,msg} : P.Res<String>}
     {==})}

def without_colon(+c: P.Cur,+d: P.Cur,+p: String,+e: P.Cur,+k: String,white: {J.ws(c) == P.Ok{p,d} : P.Res<String>},
    read: {J.str(d) == P.Ok{k,e} : P.Res<String>},fail: Fail.Failure<U32,J.tok(58,e)>) ->
    Fail.Failure<String,J.key(c)>:
  Fail.Failed{+o,+msg,eq} = fail
  Fail.Failed{o,msg,
    (%Equal.sym(P.Res<String>,J.ws(c),P.Ok{p,d},white) :
      {P.skip.a(~String,~String,~(d => P.left(~String,~U32,~J.str,~(e => J.tok(58,e)),d)),_) == P.Err{o,msg} : P.Res<String>}
     %Equal.sym(P.Res<String>,J.str(d),P.Ok{k,e},read) :
      {P.keep.a(~String,~U32,~(e => J.tok(58,e)),_) == P.Err{o,msg} : P.Res<String>}
     Equal.cong(P.Res<U32>,P.Res<String>,r => P.keep.b(String,U32,k,r),J.tok(58,e),P.Err{o,msg},eq))}

def str_no_open(+d: P.Cur,fail: Fail.Failure<U32,P.char(34,d)>) -> Fail.Failure<String,J.str(d)>:
  Fail.Failed{+o,+msg,eq} = fail
  %Equal.sym(P.Res<String>,J.str(d),Wrap.chars(Wrap.skip(P.char(34,d))),Wrap.expose(d)) : Fail.Failure<String,_>
  %Equal.sym(P.Res<U32>,P.char(34,d),P.Err{o,msg},eq) : Fail.Failure<String,Wrap.chars(Wrap.skip(_))>
  Fail.Failed{o,msg,{==}}

def no_open(+p: String,+s: String,+o: U32,+n: Nat,white: Token.All(~J.is_ws,p),stop: Token.Stopped(~J.is_ws,s),
    fault: Punct.Missing<34,s>) -> Fail.Failure<String,J.key(P.Cur{p ++ s,o,n})>:
  +d = Cur.at(p,s,o,n)
  without_string(P.Cur{p ++ s,o,n},d,p,Cur.space_run(p,s,o,n,white,stop),
    str_no_open(d,Punct.absent(34,s,P.off(d),P.fuel(d),fault)))

def bad_string(+p: String,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),white: Token.All(~J.is_ws,p),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ SCon{Chr{34},s})),lim),fault: Read.BadPath<s>) ->
    Fail.Failure<String,J.key(P.Cur{p ++ SCon{Chr{34},s},o,String.length(p ++ SCon{Chr{34},s})})>:
  +text : String = SCon{Chr{34},s}
  +n = String.length(p ++ text)
  +d = Cur.at(p,text,o,n)
  +i = P.off(d)
  +m = String.length(s)
  +j = U32.add(i,1)
  +room = Bound.fit_after(p,text,o,n,lim,cap,fit)
  +inside = Bound.tail_room(i,m,lim,cap,room)
  +bound : N.lt(Nat.add(m,U32.to_nat(j)),lim) = (%N.add_comm(U32.to_nat(j),m) : N.lt(_,lim); inside)
  without_string(P.Cur{p ++ text,o,n},d,p,Cur.space_run(p,text,o,n,white,{==}),
    Reject.quoted(s,i,P.fuel(d),lim,cap,bound,fault))

def no_colon(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    before: Token.All(~J.is_ws,p),after: Token.All(~J.is_ws,q),stop: Token.Stopped(~J.is_ws,s),fault: Punct.Missing<58,s>,
    good: G.valid(ps,SCon{Chr{34},q ++ s}),fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ (Quote.quote(ps) ++ (q ++ s)))),lim)) ->
    Fail.Failure<String,J.key(P.Cur{p ++ (Quote.quote(ps) ++ (q ++ s)),o,String.length(p ++ (Quote.quote(ps) ++ (q ++ s)))})>:
  +r = q ++ s
  +raw = Quote.quote(ps) ++ r
  +n = String.length(p ++ raw)
  +d = Key.quote_at(p,ps,r,o)
  +e = Key.after_quote(ps,r,P.off(d))
  +close = Quote.cursor(Quote.quote(ps),r,P.off(d),String.length(raw))
  +fail : Fail.Failure<U32,J.tok(58,e)> = (%close : Fail.Failure<U32,J.tok(58,_)>;
    Punct.miss(58,r,q,s,P.off(e),P.fuel(e),{==},after,stop,fault))
  without_colon(P.Cur{p ++ raw,o,n},d,p,e,Quote.text(ps),Cur.space_run(p,raw,o,n,before,{==}),
    Key.read_at(p,ps,r,o,lim,cap,good,fit),fail)
