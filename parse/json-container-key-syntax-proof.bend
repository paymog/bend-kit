import Base
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-quote-recognize-proof.bend as Read
import ./json-string-grammar-proof.bend as G
import ./json-quoted-prefix-proof.bend as Quote
import ./json-container-punctuation-proof.bend as Punct
import ./json-string-key-prefix-proof.bend as Key

type Decision<-s: String> is Type:
  Accepted{before: String,pieces: List<&2,G.ScalarPiece>,after: String,tail: String,
    form: {s == Key.source(before,pieces,after,tail) : String},leading: Token.All(~J.is_ws,before),trailing: Token.All(~J.is_ws,after),
    grammar: G.valid(pieces,SCon{Chr{34},Key.tail(after,tail)})}
  NoOpening{before: String,rest: String,form: {s == before ++ rest : String},leading: Token.All(~J.is_ws,before),
    fence: Token.Stopped(~J.is_ws,rest),fault: Punct.Missing<34,rest>}
  BadString{before: String,rest: String,form: {s == before ++ SCon{Chr{34},rest} : String},leading: Token.All(~J.is_ws,before),fault: Read.BadPath<rest>}
  NoColon{before: String,pieces: List<&2,G.ScalarPiece>,after: String,rest: String,
    form: {s == before ++ (Quote.quote(pieces) ++ (after ++ rest)) : String},leading: Token.All(~J.is_ws,before),trailing: Token.All(~J.is_ws,after),
    grammar: G.valid(pieces,SCon{Chr{34},after ++ rest}),fence: Token.Stopped(~J.is_ws,rest),fault: Punct.Missing<58,rest>}

def spelling(+s: String,+p: String,+raw: String,+ps: List<&2,G.ScalarPiece>,+t: String,
    layout: {s == p ++ SCon{Chr{34},raw} : String},quoted: {raw == Read.body(ps,t) : String}) ->
    {s == p ++ (Quote.quote(ps) ++ t) : String}:
  +a = p ++ SCon{Chr{34},raw}
  +b = p ++ SCon{Chr{34},Read.body(ps,t)}
  +c = p ++ (Quote.quote(ps) ++ t)
  Equal.trans(String,s,a,c,layout,Equal.trans(String,a,b,c,
    Equal.cong(String,String,x => p ++ SCon{Chr{34},x},raw,Read.body(ps,t),quoted),
    Equal.cong(String,String,x => p ++ x,SCon{Chr{34},Read.body(ps,t)},Quote.quote(ps) ++ t,
      Equal.sym(String,Quote.quote(ps) ++ t,SCon{Chr{34},Read.body(ps,t)},Quote.spelling(ps,t)))))

def suffix(+s: String,+p: String,+ps: List<&2,G.ScalarPiece>,+tail: String,
    form: {s == p ++ (Quote.quote(ps) ++ tail) : String},leading: Token.All(~J.is_ws,p),
    grammar: G.valid(ps,SCon{Chr{34},tail}),test: Punct.Expect<58,tail>) -> Decision<s>:
  match test:
    case Punct.Found{+w,+t,+eq,white}:
      +a = p ++ (Quote.quote(ps) ++ tail)
      +b = Key.source(p,ps,w,t)
      Accepted{p,ps,w,t,Equal.trans(String,s,a,b,form,Equal.cong(String,String,x => p ++ (Quote.quote(ps) ++ x),tail,Key.tail(w,t),eq)),leading,white,
        (%eq : G.valid(ps,SCon{Chr{34},_}); grammar)}
    case Punct.Unfound{+w,+t,+eq,white,fence,fault}:
      +a = p ++ (Quote.quote(ps) ++ tail)
      +b = p ++ (Quote.quote(ps) ++ (w ++ t))
      NoColon{p,ps,w,t,Equal.trans(String,s,a,b,form,Equal.cong(String,String,x => p ++ (Quote.quote(ps) ++ x),tail,w ++ t,eq)),leading,white,
        (%eq : G.valid(ps,SCon{Chr{34},_}); grammar),fence,fault}

def quote(+s: String,+p: String,+raw: String,
    form: {s == p ++ SCon{Chr{34},raw} : String},white: Token.All(~J.is_ws,p),result: Read.Decision<raw>) -> Decision<s>:
  match result:
    case Read.Rejected{path}: BadString{p,raw,form,white,path}
    case Read.Recognized{+ps,+tail,eq,grammar}: suffix(s,p,ps,tail,spelling(s,p,raw,ps,tail,form,eq),white,grammar,Punct.expect(58,tail))

def opening(+s: String,test: Punct.Expect<34,s>) -> Decision<s>:
  match test:
    case Punct.Found{+p,+raw,form,white}: quote(s,p,raw,form,white,Read.recognize(raw))
    case Punct.Unfound{p,rest,form,white,fence,fault}: NoOpening{p,rest,form,white,fence,fault}

def read(+s: String) -> Decision<s>:
  opening(s,Punct.expect(34,s))
