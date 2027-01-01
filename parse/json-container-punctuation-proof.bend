import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-container-proof.bend as Cur
import ./json-whitespace-split-proof.bend as White
import ./json-quote-string-failure-proof.bend as Fail
import ../bytes/append-proof.bend as Word

type Missing<-w: U32,-s: String> is Type:
  End{form: {s == SNil{} : String}}
  Wrong{head: U32,tail: String,form: {s == SCon{Chr{head},tail} : String},other: {U32.is_eq(head,w) == False{} : Bool}}

type Expect<-w: U32,-s: String> is Type:
  Found{space: String,tail: String,form: {s == space ++ SCon{Chr{w},tail} : String},white: Token.All(~J.is_ws,space)}
  Unfound{space: String,rest: String,form: {s == space ++ rest : String},white: Token.All(~J.is_ws,space),
    fence: Token.Stopped(~J.is_ws,rest),fault: Missing<w,rest>}

def choose(ok: Bool,+w: U32,+s: String,+p: String,+c: U32,+t: String,form: {s == p ++ SCon{Chr{c},t} : String},
    test: {U32.is_eq(c,w) == ok : Bool},white: Token.All(~J.is_ws,p),fence: Token.Stopped(~J.is_ws,SCon{Chr{c},t})) -> Expect<w,s>:
  match ok:
    case True{}: Found{p,t,Equal.trans(String,s,p ++ SCon{Chr{c},t},p ++ SCon{Chr{w},t},form,
      Equal.cong(U32,String,x => p ++ SCon{Chr{x},t},c,w,Word.u32_eq_true(c,w,test))),white}
    case False{}: Unfound{p,SCon{Chr{c},t},form,white,fence,Wrong{c,t,{==},test}}

def classify(rest: String,+w: U32,+s: String,+p: String,form: {s == p ++ rest : String},
    white: Token.All(~J.is_ws,p),fence: Token.Stopped(~J.is_ws,rest)) -> Expect<w,s>:
  match rest:
    case SNil{}: Unfound{p,SNil{},form,white,fence,End{{==}}}
    case SCon{Chr{+c},+t}: choose(U32.is_eq(c,w),w,s,p,c,t,form,{==},white,fence)

def view(+w: U32,+s: String,split: White.Split<s>) -> Expect<w,s>:
  White.Split{+p,+rest,form,white,fence} = split
  classify(rest,w,s,p,form,white,fence)

def expect(+w: U32,+s: String) -> Expect<w,s>:
  view(w,s,White.split(s))

def absent(+w: U32,+s: String,+o: U32,+n: Nat,fault: Missing<w,s>) -> Fail.Failure<U32,P.char(w,P.Cur{s,o,n})>:
  match fault:
    case End{eq}:
      %Equal.sym(String,s,SNil{},eq) : Fail.Failure<U32,P.char(w,P.Cur{_,o,n})>
      Fail.Failed{o,P.quote(SCon{Chr{w},SNil{}}),{==}}
    case Wrong{+c,+t,eq,no}:
      %Equal.sym(String,s,SCon{Chr{c},t},eq) : Fail.Failure<U32,P.char(w,P.Cur{_,o,n})>
      Fail.no_char(c,t,o,n,w,no)

def skipped(+w: U32,+c: P.Cur,+d: P.Cur,+p: String,white: {J.ws(c) == P.Ok{p,d} : P.Res<String>},
    fail: Fail.Failure<U32,P.char(w,d)>) -> Fail.Failure<U32,J.tok(w,c)>:
  Fail.Failed{+o,+msg,eq} = fail
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{p,d},white) : Fail.Failure<U32,J.tok.r(w,_)>
  Fail.Failed{o,msg,eq}

def miss(+w: U32,+s: String,+p: String,+t: String,+o: U32,+n: Nat,
    eq: {s == p ++ t : String},white: Token.All(~J.is_ws,p),stop: Token.Stopped(~J.is_ws,t),fault: Missing<w,t>) ->
    Fail.Failure<U32,J.tok(w,P.Cur{s,o,n})>:
  +d = Cur.at(p,t,o,n)
  %Equal.sym(String,s,p ++ t,eq) : Fail.Failure<U32,J.tok(w,P.Cur{_,o,n})>
  skipped(w,P.Cur{p ++ t,o,n},d,p,Cur.space_run(p,t,o,n,white,stop),absent(w,t,P.off(d),P.fuel(d),fault))
