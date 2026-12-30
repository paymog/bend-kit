import Base
import ./pure.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def u32_zero(+x: U32) -> {U32.add(x,0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n),U32,v => U32{v},Word.add(32n,w,Word.zero(32n)),w,L.adc_zero(32n,w,False{}))

def rfc(+date: T.Date,+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+n: U32,
  e: {T.Date{y,m,d} == date : T.Date},v: {T.DateTime.valid(T.DateTime{date,h,mi,s,n}) == True{} : Bool}) ->
  {T.rfc3339.fin(T.P{[0,0,0,n,s,mi,h,d,m,y],""}) == Some{T.DateTime.to_instant(T.DateTime{date,h,mi,s,n})} : Maybe<&2,T.Instant>}:
  +time : T.DateTime = T.DateTime{date,h,mi,s,n}
  %Equal.sym(T.Date,T.Date{y,m,d},date,e) : {T.mk(T.DateTime{_,h,mi,s,n}) == Some{T.DateTime.to_instant(time)} : Maybe<&2,T.Instant>}
  %Equal.sym(Bool,T.DateTime.valid(time),True{},v) : {T.mk.if(_,time) == Some{T.DateTime.to_instant(time)} : Maybe<&2,T.Instant>}
  {==}

def http(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+wd: U32,+month_index: U32,
  e: {U32.add(month_index,1) == m : U32},v: {T.DateTime.valid(T.DateTime{T.Date{y,m,d},h,mi,s,0}) == True{} : Bool}) ->
  {T.http_date.fin(T.P{[s,mi,h,y,month_index,d,wd],""}) == Some{T.DateTime.to_instant(T.DateTime{T.Date{y,m,d},h,mi,s,0})} : Maybe<&2,T.Instant>}:
  +time : T.DateTime = T.DateTime{T.Date{y,m,d},h,mi,s,0}
  %Equal.sym(U32,U32.add(month_index,1),m,e) : {T.mk(T.DateTime{T.Date{y,_,d},h,mi,s,0}) == Some{T.DateTime.to_instant(time)} : Maybe<&2,T.Instant>}
  %Equal.sym(Bool,T.DateTime.valid(time),True{},v) : {T.mk.if(_,time) == Some{T.DateTime.to_instant(time)} : Maybe<&2,T.Instant>}
  {==}
