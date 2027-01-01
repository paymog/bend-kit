import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-string-grammar-proof.bend as Grammar
import ./json-string-spans-proof.bend as Span
import ./json-string-driver-proof.bend as Driver
import ./json-container-proof.bend as Cur
import ./json-root-proof.bend as Root
import ./json-number-document-proof.bend as Number
import ./json-number-string-proof.bend as Text
import ./json-token-proof.bend as Token
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def appended(xs: List<&2,Span.Glyph>,+t: String) -> {Span.spelling(xs,"\"") ++ t == Span.spelling(xs,SCon{Chr{34},t}) : String}:
  match xs:
    case Nil{}: {==}
    case Con{Span.Glyph{+h,+w,v},+more}:
      +s = Span.spelling(more,"\"")
      +r = Span.spelling(more,SCon{Chr{34},t})
      Equal.cong(String,String,x => SCon{Chr{h},x},(w ++ s) ++ t,w ++ r,
        Equal.trans(String,(w ++ s) ++ t,w ++ (s ++ t),w ++ r,Token.append_assoc(w,s,t),
          Equal.cong(String,String,x => w ++ x,s ++ t,r,appended(more,t))))

def cursor(p: String,+t: String,+o: U32,+n: Nat) -> {Cur.at(p,t,o,n) == Token.advance(p,t,o,n) : P.Cur}:
  match p:
    case SNil{}: {==}
    case SCon{h,r}: cursor(r,t,U32.add(o,1),P.dec(n))

def remaining(w: String,+s: String,+o: U32) -> {P.fuel(Token.advance(w,s,o,String.length(w ++ s))) == String.length(s) : Nat}:
  match w:
    case SNil{}: {==}
    case SCon{c,t}: remaining(t,s,U32.add(o,1))

def quote(+ps: List<&2,Grammar.ScalarPiece>) -> String:
  SCon{Chr{34},Span.spelling(Grammar.glyphs(ps),"\"")}

def spelling(+ps: List<&2,Grammar.ScalarPiece>,+t: String) ->
    {quote(ps) ++ t == SCon{Chr{34},Span.spelling(Grammar.glyphs(ps),SCon{Chr{34},t})} : String}:
  +g = Grammar.glyphs(ps)
  Equal.cong(String,String,x => SCon{Chr{34},x},Span.spelling(g,"\"") ++ t,Span.spelling(g,SCon{Chr{34},t}),appended(g,t))

def text(+ps: List<&2,Grammar.ScalarPiece>) -> String:
  J.chars(Span.codes(Grammar.glyphs(ps)))

def quoted_at(+ps: List<&2,Grammar.ScalarPiece>,+t: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    valid: Grammar.valid(ps,SCon{Chr{34},t}),fit: N.lt(Nat.add(U32.to_nat(o),String.length(quote(ps) ++ t)),lim)) ->
    {J.str(P.Cur{quote(ps) ++ t,o,String.length(quote(ps) ++ t)}) == P.Ok{text(ps),Token.advance(quote(ps),t,o,String.length(quote(ps) ++ t))} : P.Res<String>}:
  +g = Grammar.glyphs(ps)
  +s = Span.spelling(g,SCon{Chr{34},t})
  +body = Span.spelling(g,"\"")
  +n = String.length(s)
  +j = U32.add(o,1)
  +bound : N.lt(Nat.add(U32.to_nat(j),n),lim) = Text.tail_room(o,n,lim,cap,(%spelling(ps,t) : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit))
  +room : N.lt(Nat.add(n,U32.to_nat(j)),lim) = (%N.add_comm(U32.to_nat(j),n) : N.lt(_,lim); bound)
  +out = Span.finish_at(g,t,j,n)
  +a = Span.quoted(g,t,o,Grammar.moves(ps,SCon{Chr{34},t},j,n,lim,cap,valid,room))
  +e = Equal.trans(P.Cur,out,Cur.at(body,t,j,n),Token.advance(body,t,j,n),Span.finish_spelling(g,t,j,n),cursor(body,t,j,n))
  %Equal.sym(String,quote(ps) ++ t,SCon{Chr{34},s},spelling(ps,t)) :
    {J.str(P.Cur{_,o,String.length(_)}) == P.Ok{text(ps),Token.advance(quote(ps),t,o,String.length(_))} : P.Res<String>}
  Equal.trans(P.Res<String>,J.str(P.Cur{SCon{Chr{34},s},o,1n+n}),P.Ok{text(ps),out},P.Ok{text(ps),Token.advance(body,t,j,n)},a,
    Equal.cong(P.Cur,P.Res<String>,x => P.Ok{text(ps),x},out,Token.advance(body,t,j,n),e))

def open_at(+ps: List<&2,Grammar.ScalarPiece>,+t: String,+o: U32,+n: Nat,+end: P.Cur,
    step: {J.str(P.Cur{quote(ps) ++ t,o,n}) == P.Ok{text(ps),end} : P.Res<String>}) ->
    {J.open(P.Cur{quote(ps) ++ t,o,n}) == P.Ok{P.Leaf{J.Str{text(ps)}},end} : P.Res<P.Step<J.Val,J.Fr>>}:
  Driver.open(Span.spelling(Grammar.glyphs(ps),"\"") ++ t,o,n,text(ps),end,step)

def at_fuel(+ps: List<&2,Grammar.ScalarPiece>,+t: String,+o: U32,+n: Nat,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fuel: {n == String.length(quote(ps) ++ t) : Nat},
    valid: Grammar.valid(ps,SCon{Chr{34},t}),fit: N.lt(Nat.add(U32.to_nat(o),String.length(quote(ps) ++ t)),lim)) ->
    {J.open(P.Cur{quote(ps) ++ t,o,n}) == P.Ok{P.Leaf{J.Str{text(ps)}},Token.advance(quote(ps),t,o,n)} : P.Res<P.Step<J.Val,J.Fr>>}:
  %Equal.sym(Nat,n,String.length(quote(ps) ++ t),fuel) :
    {J.open(P.Cur{quote(ps) ++ t,o,_}) == P.Ok{P.Leaf{J.Str{text(ps)}},Token.advance(quote(ps),t,o,_)} : P.Res<P.Step<J.Val,J.Fr>>}
  open_at(ps,t,o,String.length(quote(ps) ++ t),Token.advance(quote(ps),t,o,String.length(quote(ps) ++ t)),quoted_at(ps,t,o,lim,cap,valid,fit))

def end(+w: String,+ps: List<&2,Grammar.ScalarPiece>,+t: String) -> P.Cur:
  Token.advance(w ++ quote(ps),t,0,String.length(w ++ (quote(ps) ++ t)))

def replay(+w: String,+ps: List<&2,Grammar.ScalarPiece>,+t: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    white: Token.All(~J.is_ws,w),+fit: N.lt(String.length(w ++ (quote(ps) ++ t)),lim),valid: Grammar.valid(ps,SCon{Chr{34},t})) ->
    {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(w ++ (quote(ps) ++ t))) ==
      P.Ok{J.Str{text(ps)},Text.place(t,end(w,ps,t))} : P.Res<J.Val>}:
  +p = quote(ps)
  +input = p ++ t
  +src = w ++ input
  +n = String.length(src)
  +start = P.start(src)
  +mid = Token.advance(w,input,0,n)
  +j = P.off(mid)
  +left = P.fuel(mid)
  +stop = Text.place(input,mid)
  +v : J.Val = J.Str{text(ps)}
  +passed = Token.advance(p,t,j,left)
  +done = end(w,ps,t)
  +tail = Text.place(t,done)
  +leaf : {J.open(stop) == P.Ok{P.Leaf{v},passed} : P.Res<P.Step<J.Val,J.Fr>>} =
    at_fuel(ps,t,j,left,lim,cap,remaining(w,input,0),valid,Text.fit_after(w,input,0,n,lim,cap,fit))
  +same : {done == passed : P.Cur} = Text.advance_append(w,p,t,0,n)
  +kept : {passed == tail : P.Cur} = Equal.trans(P.Cur,passed,done,tail,Equal.sym(P.Cur,done,passed,same),Text.at_tail(w ++ p,t,0,n))
  +lead = Root.skip_before(w,input,0,n,white,{==})
  +go = Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(start),J.open(stop),P.Ok{P.Leaf{v},tail},lead,
    Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(stop),P.Ok{P.Leaf{v},passed},P.Ok{P.Leaf{v},tail},leaf,
      Equal.cong(P.Cur,P.Res<P.Step<J.Val,J.Fr>>,x => P.Ok{P.Leaf{v},x},passed,tail,kept)))
  +whole = w ++ p
  +total : N.lt(String.length(whole ++ t),lim) = (%Equal.sym(String,whole ++ t,src,Token.append_assoc(w,p,t)) : N.lt(String.length(_),lim); fit)
  +pos = Number.progress_at(whole,t,n,lim,cap,Text.prefix_room(whole,t,0,lim,total),Number.nonempty_append(w,p,{==}))
  Root.replay(start,v,t,P.off(done),P.fuel(done),go,pos)
