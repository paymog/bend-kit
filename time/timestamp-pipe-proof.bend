import Base
import ./pure.bend as T
import ./timestamp-scan-proof.bend as S
import ./timestamp-padding-proof.bend as P

type Step is Data:
  Number{width: Nat}
  Literal{a: U32,b: U32}
  Prefix{word: String}
  Name{table: List<&2,String>}
  Fraction{}
  Zone{}

def apply(op: Step,p: T.P) -> Maybe<&2,T.P>:
  match op:
    case Number{n}: T.num(n,p)
    case Literal{a,b}: T.lit2(a,b,p)
    case Prefix{w}: T.text(w,p)
    case Name{xs}: T.word(xs,p)
    case Fraction{}: T.secfrac(p)
    case Zone{}: T.zone(p)

def http_route() -> List<&2,Step>:
  [Name{T.WEEKDAYS()},Prefix{", "},Number{2n},Literal{32,32},Name{T.MONTHS()},Literal{32,32},
   Number{4n},Literal{32,32},Number{2n},Literal{58,58},Number{2n},Literal{58,58},Number{2n},Prefix{" GMT"}]

def rfc_route() -> List<&2,Step>:
  [Number{4n},Literal{45,45},Number{2n},Literal{45,45},Number{2n},Literal{84,116},
   Number{2n},Literal{58,58},Number{2n},Literal{58,58},Number{2n},Fraction{},Zone{}]

def finish(rfc: Bool,p: T.P) -> Maybe<&2,T.Instant>:
  match rfc:
    case True{}: T.rfc3339.fin(p)
    case False{}: T.http_date.fin(p)

def walk(route: List<&2,Step>,+rfc: Bool,p: T.P) -> Maybe<&2,T.Instant>:
  match route:
    case Nil{}: finish(rfc,p)
    case Con{op,rest}:
      do Maybe<&2,T.Instant>:
        q : T.P <- apply(op,p)
        walk(rest,rfc,q)

def http(+s: String) -> {T.http_date.parse(s) == walk(http_route(),False{},T.P{Nil{},s}) : Maybe<&2,T.Instant>}:
  {==}

def rfc(+s: String) -> {T.rfc3339.parse(s) == walk(rfc_route(),True{},T.P{Nil{},s}) : Maybe<&2,T.Instant>}:
  {==}

def resume(~f: T.P -> Maybe<&2,T.Instant>,m: Maybe<&2,T.P>) -> Maybe<&2,T.Instant>:
  do Maybe<&2,T.Instant>:
    q : T.P <- m
    f(q)

def hop(+op: Step,+rest: List<&2,Step>,+rfc: Bool,+p: T.P,+q: T.P,+out: Maybe<&2,T.Instant>,
  h: {apply(op,p) == Some{q} : Maybe<&2,T.P>},k: {walk(rest,rfc,q) == out : Maybe<&2,T.Instant>}) ->
  {walk(Con{op,rest},rfc,p) == out : Maybe<&2,T.Instant>}:
  %Equal.sym(Maybe<&2,T.P>,apply(op,p),Some{q},h) : {resume(v => walk(rest,rfc,v),_) == out : Maybe<&2,T.Instant>}
  k

def text(+s: String,+vs: List<&2,U32>,+tail: String,eq: {String.eq(s,s) == True{} : Bool}) ->
  {T.text(s,T.P{vs,P.cat(s,tail)}) == Some{T.P{vs,tail}} : Maybe<&2,T.P>}:
  +a = P.cat(s,tail)
  +n = String.length(s)
  %Equal.sym(String,String.take(a,n),s,S.take_append(s,tail)) : {T.lit.if(String.eq(_,s),vs,String.drop(a,n)) == Some{T.P{vs,tail}} : Maybe<&2,T.P>}
  %Equal.sym(String,String.drop(a,n),tail,S.drop_append(s,tail)) : {T.lit.if(String.eq(s,s),vs,_) == Some{T.P{vs,tail}} : Maybe<&2,T.P>}
  %Equal.sym(Bool,String.eq(s,s),True{},eq) : {T.lit.if(_,vs,tail) == Some{T.P{vs,tail}} : Maybe<&2,T.P>}
  {==}
