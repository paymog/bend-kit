import Base
import ./json.bend as J
import ./json-token-proof.bend as Token

type Split<-input: String> is Type:
  Split{prefix: String, rest: String, spelled: {input == prefix ++ rest : String},
    whitespace: Token.All(~J.is_ws,prefix), stopped: Token.Stopped(~J.is_ws,rest)}

def prepend(+c: U32,+tail: String,yes: {J.is_ws(c) == True{} : Bool},split: Split<tail>) -> Split<SCon{Chr{c},tail}>:
  Split{+prefix,+rest,spelled,white,stop} = split
  Split{SCon{Chr{c},prefix},rest,
    Equal.cong(String,String,t => SCon{Chr{c},t},tail,prefix ++ rest,spelled),(yes,white),stop}

def pick(found: Bool,+c: U32,+tail: String,h: {J.is_ws(c) == found : Bool},split: Split<tail>) -> Split<SCon{Chr{c},tail}>:
  match found:
    case False{}: Split{SNil{},SCon{Chr{c},tail},{==},Unit{},h}
    case True{}: prepend(c,tail,h,split)

def split(s: String) -> Split<s>:
  match s:
    case SNil{}: Split{SNil{},SNil{},{==},Unit{},Unit{}}
    case SCon{Chr{+c},+tail}: pick(J.is_ws(c),c,tail,{==},split(tail))
