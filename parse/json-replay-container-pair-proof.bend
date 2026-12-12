import Base
import ./parse.bend as P
import ./json-empty-container-agreement-proof.bend as EmptyContainer
import ./json-replay-delimiter-proof.bend as Mark
import ./json-container-proof.bend as Cur
import ./json-context-cursor-proof.bend as Cursor
import ./json-quoted-prefix-proof.bend as Quote
import ./json-string-progress-proof.bend as Progress
import ./json-number-string-proof.bend as Text
import ./json-replay-key-prefix-proof.bend as Exact
import ./json-token-proof.bend as Token
import bend-mathlib@0.8.0.0/nat.bend as N

def head(+p: String,+q: String,+a: U32,+b: U32) -> String:
  Mark.head(p,a) ++ Mark.head(q,b)

def source(+p: String,+q: String,+a: U32,+b: U32,+s: String) -> String:
  Mark.source(p,a,Mark.source(q,b,s))

def shape(+p: String,+q: String,+a: U32,+b: U32,+s: String) -> {head(p,q,a,b) ++ s == source(p,q,a,b,s) : String}:
  +x = Mark.head(p,a)
  +y = Mark.head(q,b)
  +r = Mark.source(q,b,s)
  Equal.trans(String,(x ++ y) ++ s,x ++ (y ++ s),source(p,q,a,b,s),Token.append_assoc(x,y,s),
    Equal.trans(String,x ++ (y ++ s),x ++ r,source(p,q,a,b,s),Equal.cong(String,String,z => x ++ z,y ++ s,r,Mark.shape(q,b,s)),Mark.shape(p,a,r)))

def positive(+x: String,+y: String,fit: N.le(1n,String.length(x))) -> N.le(1n,String.length(x ++ y)):
  +a = String.length(x)
  +b = String.length(y)
  %Equal.sym(Nat,String.length(x ++ y),Nat.add(a,b),Text.length_append(x,y)) : N.le(1n,_)
  N.le_trans(1n,a,Nat.add(a,b),fit,N.le_add_right(a,b))

def second(+p: String,+s: String,+b: U32,+c: P.Cur) -> {Cur.after(s,Cur.at(p,SCon{Chr{b},s},P.off(c),P.fuel(c))) == Text.advance_from(Mark.head(p,b),s,c) : P.Cur}:
  +i = P.off(c)
  +k = P.fuel(c)
  +h = Mark.head(p,b)
  Equal.trans(P.Cur,Cur.after(s,Cur.at(p,SCon{Chr{b},s},i,k)),Cur.at(h,s,i,k),Text.advance_from(h,s,c),Progress.last(p,b,s,i,k),Quote.cursor(h,s,i,k))

def glue(+x: String,+y: String,+s: String,+r: String,+o: U32,+n: Nat,+c: P.Cur,
    form: {r == y ++ s : String},shift: {c == Token.advance(x,r,o,n) : P.Cur}) ->
    {Text.advance_from(y,s,c) == Token.advance(x ++ y,s,o,n) : P.Cur}:
  +d = Token.advance(x,y ++ s,o,n)
  +same = Equal.trans(P.Cur,c,Token.advance(x,r,o,n),d,shift,Equal.cong(String,P.Cur,z => Token.advance(x,z,o,n),r,y ++ s,form))
  +last = Text.advance_from(y,s,d)
  Equal.trans(P.Cur,Text.advance_from(y,s,c),last,Token.advance(x ++ y,s,o,n),
    (%Equal.sym(P.Cur,c,d,same) : {Text.advance_from(y,s,_) == last : P.Cur}; {==}),
    Equal.sym(P.Cur,Token.advance(x ++ y,s,o,n),last,Text.advance_append(x,y,s,o,n)))

def cursor(+p: String,+q: String,+a: U32,+b: U32,+s: String,+o: U32) ->
    {EmptyContainer.text_end(a,b,p,q,s,o,String.length(source(p,q,a,b,s))) == P.Cur{s,P.off(Progress.consume(head(p,q,a,b),s,o)),String.length(s)} : P.Cur}:
  +x = Mark.head(p,a)
  +y = Mark.head(q,b)
  +h = head(p,q,a,b)
  +r = Mark.source(q,b,s)
  +src = source(p,q,a,b,s)
  +n = String.length(src)
  +m = String.length(h ++ s)
  +c = Cursor.str_end(p,a,r,o)
  +out = EmptyContainer.text_end(a,b,p,q,s,o,n)
  +between = Token.advance(h,s,o,n)
  +l = Text.advance_from(y,s,c)
  +post = Progress.consume(h,s,o)
  +shift = Equal.trans(P.Cur,c,Progress.consume(x,r,o),Token.advance(x,r,o,n),Progress.through(p,a,r,o),
    Equal.trans(P.Cur,Progress.consume(x,r,o),Token.advance(x,r,o,String.length(x ++ r)),Token.advance(x,r,o,n),Quote.cursor(x,r,o,String.length(x ++ r)),
      Equal.cong(Nat,P.Cur,k => Token.advance(x,r,o,k),String.length(x ++ r),n,Equal.cong(String,Nat,String.length,x ++ r,src,Mark.shape(p,a,r)))))
  +walk = Equal.trans(P.Cur,out,l,between,second(q,s,b,c),glue(x,y,s,r,o,n,c,Equal.sym(String,y ++ s,r,Mark.shape(q,b,s)),shift))
  +done = Equal.trans(P.Cur,between,Token.advance(h,s,o,m),post,
    Equal.cong(Nat,P.Cur,k => Token.advance(h,s,o,k),n,m,Equal.cong(String,Nat,String.length,src,h ++ s,Equal.sym(String,h ++ s,src,shape(p,q,a,b,s)))),
    Equal.sym(P.Cur,post,Token.advance(h,s,o,m),Quote.cursor(h,s,o,m)))
  +rest : P.Cur = P.Cur{s,P.off(post),String.length(s)}
  Equal.trans(P.Cur,out,between,rest,walk,Equal.trans(P.Cur,between,post,rest,done,Exact.as_tail(h,s,o)))
