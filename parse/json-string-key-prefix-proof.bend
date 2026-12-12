import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-container-proof.bend as Cur
import ./json-quoted-prefix-proof.bend as Quote
import ./json-string-grammar-proof.bend as G
import ./json-token-proof.bend as Token
import ./json-number-string-proof.bend as Bound
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def tail(+q: String,+s: String) -> String:
  q ++ SCon{Chr{58},s}

def source(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+s: String) -> String:
  p ++ (Quote.quote(ps) ++ tail(q,s))

def quote_at(+p: String,+ps: List<&2,G.ScalarPiece>,+r: String,+o: U32) -> P.Cur:
  +text = Quote.quote(ps) ++ r
  Cur.at(p,text,o,String.length(p ++ text))

def after_quote(+ps: List<&2,G.ScalarPiece>,+r: String,+i: U32) -> P.Cur:
  +p = Quote.quote(ps)
  Token.advance(p,r,i,String.length(p ++ r))

def colon(+q: String,+s: String,+d: P.Cur) -> P.Cur:
  Cur.after(s,Cur.at(q,SCon{Chr{58},s},P.off(d),P.fuel(d)))

def at_tail(+ps: List<&2,G.ScalarPiece>,+q: String,+s: String,+i: U32,white: Token.All(~J.is_ws,q)) ->
    {J.tok(58,after_quote(ps,tail(q,s),i)) == P.Ok{58,colon(q,s,after_quote(ps,tail(q,s),i))} : P.Res<U32>}:
  +p = Quote.quote(ps)
  +r = tail(q,s)
  +n = String.length(p ++ r)
  +d = after_quote(ps,r,i)
  %Equal.sym(P.Cur,d,Cur.at(p,r,i,n),Equal.sym(P.Cur,Cur.at(p,r,i,n),d,Quote.cursor(p,r,i,n))) :
    {J.tok(58,_) == P.Ok{58,colon(q,s,d)} : P.Res<U32>}
  Cur.tok_at(58,q,s,P.off(d),P.fuel(d),white,{==})

def read_at(+p: String,+ps: List<&2,G.ScalarPiece>,+r: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    valid: G.valid(ps,SCon{Chr{34},r}),fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ (Quote.quote(ps) ++ r))),lim)) ->
    {J.str(quote_at(p,ps,r,o)) == P.Ok{Quote.text(ps),after_quote(ps,r,P.off(quote_at(p,ps,r,o)))} : P.Res<String>}:
  +input = Quote.quote(ps) ++ r
  +n = String.length(p ++ input)
  +mid = quote_at(p,ps,r,o)
  +i = P.off(mid)
  +k = P.fuel(mid)
  +len = String.length(input)
  +room : N.lt(Nat.add(U32.to_nat(i),len),lim) = Bound.fit_after(p,input,o,n,lim,cap,fit)
  +fuel : {k == len : Nat} = Quote.remaining(p,input,o)
  %Equal.sym(Nat,k,len,fuel) : {J.str(P.Cur{input,i,_}) == P.Ok{Quote.text(ps),after_quote(ps,r,i)} : P.Res<String>}
  Quote.quoted_at(ps,r,i,lim,cap,valid,room)

def replay(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    before: Token.All(~J.is_ws,p),after: Token.All(~J.is_ws,q),good: G.valid(ps,SCon{Chr{34},tail(q,s)}),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(source(p,ps,q,s))),lim)) ->
    {J.key(P.Cur{source(p,ps,q,s),o,String.length(source(p,ps,q,s))}) ==
      P.Ok{Quote.text(ps),colon(q,s,after_quote(ps,tail(q,s),P.off(quote_at(p,ps,tail(q,s),o))))} : P.Res<String>}:
  +src = source(p,ps,q,s)
  +r = tail(q,s)
  +mid = quote_at(p,ps,r,o)
  +i = P.off(mid)
  +d = after_quote(ps,r,i)
  Cur.key_end(P.Cur{src,o,String.length(src)},mid,d,colon(q,s,d),p,Quote.text(ps),
    Cur.space_run(p,Quote.quote(ps) ++ r,o,String.length(src),before,{==}),read_at(p,ps,r,o,lim,cap,good,fit),at_tail(ps,q,s,i,after))
