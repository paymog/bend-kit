import Base
import ./pure.bend as T
import bend-kit-int@0.3.0.0/int.bend as I
import ./word64-proof.bend as B64
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def u32_zero(+x: U32) -> {U32.add(x,0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n),U32,v => U32{v},Word.add(32n,w,Word.zero(32n)),w,L.adc_zero(32n,w,False{}))

def i64_zero(+x: I.I64) -> {I.I64.add(x,T.i64(0)) == x : I.I64}:
  +v = x
  B64.by_bits(I.I64.add(v,T.i64(0)),v,
    Equal.trans(Word(64n),B64.bits(I.I64.add(v,T.i64(0))),Word.add(64n,B64.bits(v),Word.zero(64n)),B64.bits(v),B64.add(v,T.i64(0)),L.adc_zero(64n,B64.bits(v),False{})))

def add_zero(+s: I.I64,+n: U32,h: {U32.is_ge(n,1000000000) == False{} : Bool}) ->
  {T.Instant.add(T.Instant{s,n},T.Duration.zero()) == T.Instant{s,n} : T.Instant}:
  %Equal.sym(U32,U32.add(n,0),n,u32_zero(n)) :
    {T.Instant.of(T.Duration.carry(U32.is_ge(_,1000000000),I.I64.add(s,T.i64(0)),_)) == T.Instant{s,n} : T.Instant}
  %Equal.sym(Bool,U32.is_ge(n,1000000000),False{},h) :
    {T.Instant.of(T.Duration.carry(_,I.I64.add(s,T.i64(0)),n)) == T.Instant{s,n} : T.Instant}
  Equal.cong(I.I64,T.Instant,v => T.Instant{v,n},I.I64.add(s,T.i64(0)),s,i64_zero(s))

def utc(+s: I.I64,+n: U32,h: {U32.is_ge(n,1000000000) == False{} : Bool}) ->
  {T.rfc3339.shift(Some{T.Instant{s,n}},0,0,0) == Some{T.Instant{s,n}} : Maybe<&2,T.Instant>}:
  Equal.cong(T.Instant,Maybe<&2,T.Instant>,v => Some{v},T.Instant.add(T.Instant{s,n},T.Duration.zero()),T.Instant{s,n},add_zero(s,n,h))

def rfc(+date: T.Date,+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+n: U32,
  e: {T.Date{y,m,d} == date : T.Date},v: {T.DateTime.valid(T.DateTime{date,h,mi,s,n}) == True{} : Bool},
  bound: {U32.is_ge(n,1000000000) == False{} : Bool}) ->
  {T.rfc3339.fin(T.P{[0,0,0,n,s,mi,h,d,m,y],""}) == Some{T.DateTime.to_instant(T.DateTime{date,h,mi,s,n})} : Maybe<&2,T.Instant>}:
  +time : T.DateTime = T.DateTime{date,h,mi,s,n}
  %Equal.sym(T.Date,T.Date{y,m,d},date,e) : {T.rfc3339.shift(T.mk(T.DateTime{_,h,mi,s,n}),0,0,0) == Some{T.DateTime.to_instant(time)} : Maybe<&2,T.Instant>}
  %Equal.sym(Bool,T.DateTime.valid(time),True{},v) : {T.rfc3339.shift(T.mk.if(_,time),0,0,0) == Some{T.DateTime.to_instant(time)} : Maybe<&2,T.Instant>}
  utc(I.I64.add(I.I64.mul(T.Date.to_days(date),T.i64(86400)),T.i64(U32.add(U32.add(U32.mul(h,3600),U32.mul(mi,60)),s))),n,bound)

def http(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+wd: U32,+month_index: U32,
  e: {U32.add(month_index,1) == m : U32},v: {T.DateTime.valid(T.DateTime{T.Date{y,m,d},h,mi,s,0}) == True{} : Bool}) ->
  {T.http_date.fin(T.P{[s,mi,h,y,month_index,d,wd],""}) == Some{T.DateTime.to_instant(T.DateTime{T.Date{y,m,d},h,mi,s,0})} : Maybe<&2,T.Instant>}:
  +time : T.DateTime = T.DateTime{T.Date{y,m,d},h,mi,s,0}
  %Equal.sym(U32,U32.add(month_index,1),m,e) : {T.mk(T.DateTime{T.Date{y,_,d},h,mi,s,0}) == Some{T.DateTime.to_instant(time)} : Maybe<&2,T.Instant>}
  %Equal.sym(Bool,T.DateTime.valid(time),True{},v) : {T.mk.if(_,time) == Some{T.DateTime.to_instant(time)} : Maybe<&2,T.Instant>}
  {==}
