import Base
import ./pure.bend as T
import ./timestamp-instant-proof.bend as Instant
import ./timestamp-rfc-proof.bend as RFC
import ./timestamp-http-proof.bend as HTTP

def parse(~decode: String -> Maybe<&2,T.Instant>,m: Maybe<&2,String>) -> Maybe<&2,T.Instant>:
  match m:
    case None{}: None{}
    case Some{s}: decode(s)

def nanos(t: T.DateTime) -> U32:
  match t:
    case T.DateTime{_,_,_,_,n}: n

def format_replay(~format: T.DateTime -> String,~decode: String -> Maybe<&2,T.Instant>,+t: T.DateTime,
  inverse: {T.DateTime.of_instant(T.DateTime.to_instant(t)) == Some{t} : Maybe<&2,T.DateTime>},
  replay: {decode(format(t)) == Some{T.DateTime.to_instant(t)} : Maybe<&2,T.Instant>}) ->
  {parse(~decode,T.fmt.map(~format,T.DateTime.of_instant(T.DateTime.to_instant(t)))) == Some{T.DateTime.to_instant(t)} : Maybe<&2,T.Instant>}:
  %Equal.sym(Maybe<&2,T.DateTime>,T.DateTime.of_instant(T.DateTime.to_instant(t)),Some{t},inverse) :
    {parse(~decode,T.fmt.map(~format,_)) == Some{T.DateTime.to_instant(t)} : Maybe<&2,T.Instant>}
  replay

def rfc_fields(+t: T.DateTime,+valid: {T.DateTime.valid(t) == True{} : Bool}) ->
  {parse(~T.rfc3339.parse,T.rfc3339(T.DateTime.to_instant(t))) == Some{T.DateTime.to_instant(t)} : Maybe<&2,T.Instant>}:
  match t:
    case T.DateTime{T.Date{+y,+m,+d},+h,+mi,+s,+n}:
      format_replay(~T.DateTime.rfc3339,~T.rfc3339.parse,T.DateTime{T.Date{y,m,d},h,mi,s,n},
        Instant.roundtrip(y,m,d,h,mi,s,n,valid),RFC.roundtrip(y,m,d,h,mi,s,n,valid))

def http_second(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+n: U32,+zero: {n == 0 : U32},
  valid: {T.DateTime.valid(T.DateTime{T.Date{y,m,d},h,mi,s,n}) == True{} : Bool}) ->
  {parse(~T.http_date.parse,T.http_date(T.DateTime.to_instant(T.DateTime{T.Date{y,m,d},h,mi,s,n}))) == Some{T.DateTime.to_instant(T.DateTime{T.Date{y,m,d},h,mi,s,n})} : Maybe<&2,T.Instant>}:
  +date : T.Date = T.Date{y,m,d}
  +t : T.DateTime = T.DateTime{date,h,mi,s,0}
  +v : {T.DateTime.valid(t) == True{} : Bool} = (%zero : {T.DateTime.valid(T.DateTime{date,h,mi,s,_}) == True{} : Bool}; valid)
  %Equal.sym(U32,n,0,zero) :
    {parse(~T.http_date.parse,T.http_date(T.DateTime.to_instant(T.DateTime{date,h,mi,s,_}))) == Some{T.DateTime.to_instant(T.DateTime{date,h,mi,s,_})} : Maybe<&2,T.Instant>}
  format_replay(~T.DateTime.http_date,~T.http_date.parse,t,Instant.roundtrip(y,m,d,h,mi,s,0,v),HTTP.roundtrip(y,m,d,h,mi,s,v))

def http_fields(+t: T.DateTime,zero: {nanos(t) == 0 : U32},valid: {T.DateTime.valid(t) == True{} : Bool}) ->
  {parse(~T.http_date.parse,T.http_date(T.DateTime.to_instant(t))) == Some{T.DateTime.to_instant(t)} : Maybe<&2,T.Instant>}:
  match t:
    case T.DateTime{T.Date{y,m,d},h,mi,s,n}: http_second(y,m,d,h,mi,s,n,zero,valid)

def rfc(+i: T.Instant,+t: T.DateTime,valid: {T.DateTime.valid(t) == True{} : Bool},rep: {i == T.DateTime.to_instant(t) : T.Instant}) ->
  {parse(~T.rfc3339.parse,T.rfc3339(i)) == Some{i} : Maybe<&2,T.Instant>}:
  %Equal.sym(T.Instant,i,T.DateTime.to_instant(t),rep) : {parse(~T.rfc3339.parse,T.rfc3339(_)) == Some{_} : Maybe<&2,T.Instant>}
  rfc_fields(t,valid)

def http(+i: T.Instant,+t: T.DateTime,zero: {nanos(t) == 0 : U32},valid: {T.DateTime.valid(t) == True{} : Bool},
  rep: {i == T.DateTime.to_instant(t) : T.Instant}) ->
  {parse(~T.http_date.parse,T.http_date(i)) == Some{i} : Maybe<&2,T.Instant>}:
  %Equal.sym(T.Instant,i,T.DateTime.to_instant(t),rep) : {parse(~T.http_date.parse,T.http_date(_)) == Some{_} : Maybe<&2,T.Instant>}
  http_fields(t,zero,valid)
