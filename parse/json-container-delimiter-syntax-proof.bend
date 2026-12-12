import Base
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-whitespace-split-proof.bend as White
import ./json-container-punctuation-proof.bend as Punct
import ./json-suffix-agreement-proof.bend as Suffix
import ../bytes/append-proof.bend as Word

type Delimiter<-close: U32,-s: String> is Type:
  More{white: String,tail: String,form: {s == white ++ SCon{Chr{44},tail} : String},spaces: Token.All(~J.is_ws,white)}
  EndContainer{white: String,tail: String,form: {s == white ++ SCon{Chr{close},tail} : String},spaces: Token.All(~J.is_ws,white)}
  Invalid{white: String,rest: String,form: {s == white ++ rest : String},spaces: Token.All(~J.is_ws,white),stop: Suffix.nonspace(rest),
    comma: Punct.Missing<44,rest>,end: Punct.Missing<close,rest>}

def form_at(+s: String,+p: String,+c: U32,+k: U32,+t: String,form: {s == p ++ SCon{Chr{c},t} : String},same: {U32.is_eq(c,k) == True{} : Bool}) ->
    {s == p ++ SCon{Chr{k},t} : String}:
  Equal.trans(String,s,p ++ SCon{Chr{c},t},p ++ SCon{Chr{k},t},form,
    Equal.cong(U32,String,x => p ++ SCon{Chr{x},t},c,k,Word.u32_eq_true(c,k,same)))

def classify(comma: Bool,close: Bool,+c: U32,+end: U32,+s: String,+p: String,+t: String,
    form: {s == p ++ SCon{Chr{c},t} : String},spaces: Token.All(~J.is_ws,p),stop: Suffix.nonspace(SCon{Chr{c},t}),
    e1: {U32.is_eq(c,44) == comma : Bool},e2: {U32.is_eq(c,end) == close : Bool}) -> Delimiter<end,s>:
  match comma close:
    case True{} _: More{p,t,form_at(s,p,c,44,t,form,e1),spaces}
    case False{} True{}: EndContainer{p,t,form_at(s,p,c,end,t,form,e2),spaces}
    case False{} False{}: Invalid{p,SCon{Chr{c},t},form,spaces,stop,Punct.Wrong{c,t,{==},e1},Punct.Wrong{c,t,{==},e2}}

def rest(r: String,+end: U32,+s: String,+p: String,form: {s == p ++ r : String},spaces: Token.All(~J.is_ws,p),stop: Token.Stopped(~J.is_ws,r)) -> Delimiter<end,s>:
  match r:
    case SNil{}: Invalid{p,SNil{},form,spaces,Unit{},Punct.End{{==}},Punct.End{{==}}}
    case SCon{Chr{+c},+t}: classify(U32.is_eq(c,44),U32.is_eq(c,end),c,end,s,p,t,form,spaces,stop,{==},{==})

def choose(+end: U32,+s: String,split: White.Split<s>) -> Delimiter<end,s>:
  White.Split{+p,+r,form,spaces,stop} = split
  rest(r,end,s,p,form,spaces,stop)

def read(+end: U32,+s: String) -> Delimiter<end,s>:
  choose(end,s,White.split(s))
