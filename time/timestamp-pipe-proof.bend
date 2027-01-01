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

# Each static parser continuation implements the remaining route.
def link.result(~f: T.P -> Maybe<&2,T.Instant>,+m: Maybe<&2,T.P>,+rest: List<&2,Step>,
  k: @+q: T.P -> {f(q) == walk(rest,True{},q) : Maybe<&2,T.Instant>}) ->
  {T.next(~f,m) == Maybe.bind(&2,T.P,T.Instant,m,q => walk(rest,True{},q)) : Maybe<&2,T.Instant>}:
  match m:
    case None{}: {==}
    case Some{+q}: k(q)

def link(~f: T.P -> Maybe<&2,T.Instant>,+op: Step,+rest: List<&2,Step>,+p: T.P,
  k: @+q: T.P -> {f(q) == walk(rest,True{},q) : Maybe<&2,T.Instant>}) ->
  {T.next(~f,apply(op,p)) == walk(Con{op,rest},True{},p) : Maybe<&2,T.Instant>}:
  link.result(~f,apply(op,p),rest,k)

def rfc(+s: String) -> {T.rfc3339.parse(s) == walk(rfc_route(),True{},T.P{Nil{},s}) : Maybe<&2,T.Instant>}:
  +z : List<&2,Step> = [Zone{}]
  +frac : List<&2,Step> = Fraction{} <> z
  +sec : List<&2,Step> = Number{2n} <> frac
  +colon : List<&2,Step> = Literal{58,58} <> sec
  +min : List<&2,Step> = Number{2n} <> colon
  +clock : List<&2,Step> = Number{2n} <> Literal{58,58} <> min
  +day : List<&2,Step> = Number{2n} <> Literal{84,116} <> clock
  +month : List<&2,Step> = Number{2n} <> Literal{45,45} <> day
  link(~T.rfc3339.before_month,Number{4n},Literal{45,45} <> month,T.P{Nil{},s},y =>
    link(~T.rfc3339.month,Literal{45,45},month,y,m =>
    link(~T.rfc3339.before_day,Number{2n},Literal{45,45} <> day,m,q =>
    link(~T.rfc3339.day,Literal{45,45},day,q,d =>
    link(~T.rfc3339.before_clock,Number{2n},Literal{84,116} <> clock,d,a =>
    link(~T.rfc3339.clock,Literal{84,116},clock,a,h =>
    link(~T.rfc3339.before_minutes,Number{2n},Literal{58,58} <> min,h,b =>
    link(~T.rfc3339.minutes,Literal{58,58},min,b,v =>
    link(~T.rfc3339.before_seconds,Number{2n},colon,v,c =>
    link(~T.rfc3339.seconds,Literal{58,58},sec,c,t =>
    link(~T.rfc3339.fraction,Number{2n},frac,t,u =>
    link(~T.rfc3339.zone,Fraction{},z,u,f =>
    link(~T.rfc3339.fin,Zone{},Nil{},f,p => {==})))))))))))))

def hop(+op: Step,+rest: List<&2,Step>,+rfc: Bool,+p: T.P,+q: T.P,+out: Maybe<&2,T.Instant>,
  h: {apply(op,p) == Some{q} : Maybe<&2,T.P>},k: {walk(rest,rfc,q) == out : Maybe<&2,T.Instant>}) ->
  {walk(Con{op,rest},rfc,p) == out : Maybe<&2,T.Instant>}:
  %Equal.sym(Maybe<&2,T.P>,apply(op,p),Some{q},h) : {Maybe.bind(&2,T.P,T.Instant,_,v => walk(rest,rfc,v)) == out : Maybe<&2,T.Instant>}
  k

def text(+s: String,+vs: List<&2,U32>,+tail: String,eq: {String.eq(s,s) == True{} : Bool}) ->
  {T.text(s,T.P{vs,P.cat(s,tail)}) == Some{T.P{vs,tail}} : Maybe<&2,T.P>}:
  +a = P.cat(s,tail)
  +n = String.length(s)
  %Equal.sym(String,String.take(a,n),s,S.take_append(s,tail)) : {T.lit.if(String.eq(_,s),vs,String.drop(a,n)) == Some{T.P{vs,tail}} : Maybe<&2,T.P>}
  %Equal.sym(String,String.drop(a,n),tail,S.drop_append(s,tail)) : {T.lit.if(String.eq(s,s),vs,_) == Some{T.P{vs,tail}} : Maybe<&2,T.P>}
  %Equal.sym(Bool,String.eq(s,s),True{},eq) : {T.lit.if(_,vs,tail) == Some{T.P{vs,tail}} : Maybe<&2,T.P>}
  {==}
