import Base
import ./parse.bend as P
import ./json-string-key-prefix-proof.bend as Text
import ./json-string-grammar-proof.bend as G
import ./json-string-progress-proof.bend as Progress
import ./json-quoted-prefix-proof.bend as Quote
import ./json-number-string-proof.bend as Number
import ./json-container-proof.bend as Cur
import ./json-token-proof.bend as Token
import bend-mathlib@0.8.0.0/nat.bend as N

def head(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String) -> String:
  p ++ (Quote.quote(ps) ++ (q ++ ":"))

def form(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+r: String) ->
    {head(p,ps,q) ++ r == Text.source(p,ps,q,r) : String}:
  +s = Quote.quote(ps)
  +c = q ++ ":"
  Equal.trans(String,head(p,ps,q) ++ r,p ++ ((s ++ c) ++ r),Text.source(p,ps,q,r),Token.append_assoc(p,s ++ c,r),
    Equal.cong(String,String,x => p ++ x,(s ++ c) ++ r,s ++ Text.tail(q,r),
      Equal.trans(String,(s ++ c) ++ r,s ++ (c ++ r),s ++ Text.tail(q,r),Token.append_assoc(s,c,r),
        Equal.cong(String,String,x => s ++ x,c ++ r,Text.tail(q,r),Token.append_assoc(q,":",r)))))

def colon_eq(+q: String,+r: String,+d: P.Cur) -> {Text.colon(q,r,d) == Number.advance_from(q ++ ":",r,d) : P.Cur}:
  +i = P.off(d)
  +n = P.fuel(d)
  +h = q ++ ":"
  Equal.trans(P.Cur,Text.colon(q,r,d),Cur.at(h,r,i,n),Number.advance_from(h,r,d),Progress.last(q,58,r,i,n),Quote.cursor(h,r,i,n))

def start_quote(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+r: String,+o: U32) ->
    {Text.after_quote(ps,Text.tail(q,r),P.off(Text.quote_at(p,ps,Text.tail(q,r),o))) ==
      Number.advance_from(Quote.quote(ps),Text.tail(q,r),Token.advance(p,Quote.quote(ps) ++ Text.tail(q,r),o,String.length(Text.source(p,ps,q,r)))) : P.Cur}:
  +b = Text.tail(q,r)
  +w = Quote.quote(ps)
  +text = w ++ b
  +n = String.length(Text.source(p,ps,q,r))
  +c = Text.quote_at(p,ps,b,o)
  +d = Token.advance(p,text,o,n)
  +i = P.off(c)
  +k = P.fuel(c)
  +m = String.length(text)
  Equal.trans(P.Cur,Text.after_quote(ps,b,i),Number.advance_from(w,b,c),Number.advance_from(w,b,d),
    Equal.cong(Nat,P.Cur,x => Token.advance(w,b,i,x),m,k,Equal.sym(Nat,k,m,Quote.remaining(p,text,o))),
    (%Quote.cursor(p,text,o,n) : {Number.advance_from(w,b,c) == Number.advance_from(w,b,_) : P.Cur}; {==}))
def after_tail(+p: String,+w: String,+c: String,+r: String,+a: String,+b: String,+o: U32,+n: Nat,eq: {a == b : String}) ->
    {Number.advance_from(c,r,Number.advance_from(w,a,Token.advance(p,w ++ a,o,n))) ==
      Number.advance_from(c,r,Number.advance_from(w,b,Token.advance(p,w ++ b,o,n))) : P.Cur}:
  %eq : {Number.advance_from(c,r,Number.advance_from(w,a,Token.advance(p,w ++ a,o,n))) ==
    Number.advance_from(c,r,Number.advance_from(w,_,Token.advance(p,w ++ _,o,n))) : P.Cur}
  {==}


def end(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+r: String,+o: U32) ->
    {Text.colon(q,r,Text.after_quote(ps,Text.tail(q,r),P.off(Text.quote_at(p,ps,Text.tail(q,r),o)))) == Progress.consume(head(p,ps,q),r,o) : P.Cur}:
  +w = Quote.quote(ps)
  +c = q ++ ":"
  +a = Text.tail(q,r)
  +h = head(p,ps,q)
  +n = String.length(Text.source(p,ps,q,r))
  +len = String.length(h ++ r)
  +d = Text.after_quote(ps,a,P.off(Text.quote_at(p,ps,a,o)))
  +e = Number.advance_from(w,a,Token.advance(p,w ++ a,o,n))
  +assoc = Token.append_assoc(q,":",r)
  +trace : {Number.advance_from(c,r,e) == Number.end3(p,w,c,r,o,n) : P.Cur} =
    after_tail(p,w,c,r,a,c ++ r,o,n,Equal.sym(String,c ++ r,a,assoc))
  +tails = Equal.trans(P.Cur,Text.colon(q,r,d),Number.advance_from(c,r,d),Number.advance_from(c,r,e),colon_eq(q,r,d),
    (%start_quote(p,ps,q,r,o) : {Number.advance_from(c,r,d) == Number.advance_from(c,r,_) : P.Cur}; {==}))
  +path = Equal.trans(P.Cur,Number.advance_from(c,r,e),Number.end3(p,w,c,r,o,n),Token.advance(h,r,o,n),trace,
    Equal.sym(P.Cur,Token.advance(h,r,o,n),Number.end3(p,w,c,r,o,n),Number.advance_three(p,w,c,r,o,n)))
  +last = Equal.trans(P.Cur,Token.advance(h,r,o,n),Token.advance(h,r,o,len),Progress.consume(h,r,o),
    Equal.cong(Nat,P.Cur,x => Token.advance(h,r,o,x),n,len,Equal.cong(String,Nat,String.length,Text.source(p,ps,q,r),h ++ r,Equal.sym(String,h ++ r,Text.source(p,ps,q,r),form(p,ps,q,r)))),
    Equal.sym(P.Cur,Progress.consume(h,r,o),Token.advance(h,r,o,len),Quote.cursor(h,r,o,len)))
  Equal.trans(P.Cur,Text.colon(q,r,d),Number.advance_from(c,r,e),Progress.consume(h,r,o),tails,
    Equal.trans(P.Cur,Number.advance_from(c,r,e),Token.advance(h,r,o,n),Progress.consume(h,r,o),path,last))

def as_tail(+p: String,+r: String,+o: U32) ->
    {Progress.consume(p,r,o) == P.Cur{r,P.off(Progress.consume(p,r,o)),String.length(r)} : P.Cur}:
  +n = String.length(p ++ r)
  +a = Progress.consume(p,r,o)
  +b = Token.advance(p,r,o,n)
  +eq = Quote.cursor(p,r,o,n)
  +x = P.off(a)
  +y = P.off(b)
  Equal.trans(P.Cur,a,P.Cur{r,x,P.fuel(a)},P.Cur{r,x,String.length(r)},
    (%Equal.sym(P.Cur,a,b,eq) : {_ == P.Cur{r,P.off(_),P.fuel(_)} : P.Cur}; Number.at_tail(p,r,o,n)),
    Equal.cong(Nat,P.Cur,k => P.Cur{r,x,k},P.fuel(a),String.length(r),Progress.remaining(p,r,o)))

def cursor(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+r: String,+o: U32) ->
    {Text.colon(q,r,Text.after_quote(ps,Text.tail(q,r),P.off(Text.quote_at(p,ps,Text.tail(q,r),o)))) ==
      P.Cur{r,P.off(Progress.consume(head(p,ps,q),r,o)),String.length(r)} : P.Cur}:
  +h = head(p,ps,q)
  +a = Text.tail(q,r)
  +mid = Text.quote_at(p,ps,a,o)
  +before = Text.colon(q,r,Text.after_quote(ps,a,P.off(mid)))
  +next = Progress.consume(h,r,o)
  Equal.trans(P.Cur,before,next,P.Cur{r,P.off(next),String.length(r)},end(p,ps,q,r,o),as_tail(h,r,o))
