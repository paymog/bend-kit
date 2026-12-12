import Base
import ./pure.bend as T
import ./civil-days-proof.bend as Civil
import ./civil-valid-proof.bend as V
import ./timestamp-fields-proof.bend as Fields
import ./timestamp-clock-proof.bend as C
import ./timestamp-day-budget-proof.bend as B
import ./timestamp-day-split-proof.bend as Split
import ./timestamp-word-value-proof.bend as W
import ./timestamp-floor-apply-proof.bend as F
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def clock_value(+w: Word(64n),+b: U32,+p: Nat,eq: {w == W.bits(T.i64(b)) : Word(64n)},v: {U32.to_nat(b) == p : Nat}) ->
  {Word.to_nat(64n,w) == p : Nat}:
  %Equal.sym(Word(64n),w,W.bits(T.i64(b)),eq) : {Word.to_nat(64n,_) == p : Nat}
  Equal.trans(Nat,Word.to_nat(64n,W.bits(T.i64(b))),U32.to_nat(b),p,W.i32(b),v)

def clock_bounds(+p: Nat,e: {U32.to_nat(86400) == p : Nat},pos: N.lt(0n,p),+hi: N.le(p,L.pow2(17n))) -> Split.Bounds<p,L.pow2(63n)>:
  Split.Bounds{{==},clock_value(F.day_word(),86400,p,{==},e),pos,B.clock_bound(p,hi),B.packed_bound(p,hi)}

def split_at(+z: U32,+s: U32,+n: U32,+p: Nat,ok: N.lt(U32.to_nat(s),p),limits: Split.Bounds<p,L.pow2(63n)>) ->
  {T.DateTime.of_instant(T.Instant{I.I64.add(I.I64.mul(I.I64.sub(T.i64(z),T.i64(T.Z.EPOCH())),T.i64(86400)),T.i64(s)),n}) ==
    T.DateTime.at(T.Date.of_days(I.I64.sub(T.i64(z),T.i64(T.Z.EPOCH()))),s,n) : Maybe<&2,T.DateTime>}:
  match z s:
    case U32{+a} U32{+b}:
      +day : U32 = U32{a}
      +sod : U32 = U32{b}
      +epoch = T.Z.EPOCH()
      Split.split(Nat.is_lt(U32.to_nat(day),U32.to_nat(epoch)),day,epoch,sod,n,p,L.pow2(63n),{==},ok,limits)

def at(+date: T.Date,+h: U32,+m: U32,+s: U32,+n: U32,+v: U32,
  eh: {U32.div(v,3600) == h : U32},em: {U32.mod(U32.div(v,60),60) == m : U32},es: {U32.mod(v,60) == s : U32}) ->
  {T.DateTime.at(Some{date},v,n) == Some{T.DateTime{date,h,m,s,n}} : Maybe<&2,T.DateTime>}:
  %eh : {Some{T.DateTime{date,U32.div(v,3600),U32.mod(U32.div(v,60),60),U32.mod(v,60),n}} == Some{T.DateTime{date,_,m,s,n}} : Maybe<&2,T.DateTime>}
  %em : {Some{T.DateTime{date,U32.div(v,3600),U32.mod(U32.div(v,60),60),U32.mod(v,60),n}} == Some{T.DateTime{date,U32.div(v,3600),_,s,n}} : Maybe<&2,T.DateTime>}
  %es : {Some{T.DateTime{date,U32.div(v,3600),U32.mod(U32.div(v,60),60),U32.mod(v,60),n}} == Some{T.DateTime{date,U32.div(v,3600),U32.mod(U32.div(v,60),60),_,n}} : Maybe<&2,T.DateTime>}
  {==}

def bridge(+date: T.Date,+h: U32,+m: U32,+s: U32,+n: U32,+p: Nat,bounds: Split.Bounds<p,L.pow2(63n)>,
  day: {T.Date.of_days(T.Date.to_days(date)) == Some{date} : Maybe<&2,T.Date>},clock: C.Clock<C.seconds(h,m,s),h,m,s,p>) ->
  {T.DateTime.of_instant(T.DateTime.to_instant(T.DateTime{date,h,m,s,n})) == Some{T.DateTime{date,h,m,s,n}} : Maybe<&2,T.DateTime>}:
  C.Clock{eh,em,es,fit} = clock
  +t : T.DateTime = T.DateTime{date,h,m,s,n}
  +v = C.seconds(h,m,s)
  +a = T.DateTime.at(T.Date.of_days(T.Date.to_days(date)),v,n)
  Equal.trans(Maybe<&2,T.DateTime>,T.DateTime.of_instant(T.DateTime.to_instant(t)),a,Some{t},split_at(T.Date.to_z(date),v,n,p,fit,bounds),
    (%Equal.sym(Maybe<&2,T.Date>,T.Date.of_days(T.Date.to_days(date)),Some{date},day) : {T.DateTime.at(_,v,n) == Some{t} : Maybe<&2,T.DateTime>};
     at(date,h,m,s,n,v,eh,em,es)))

def time_limit(+x: U32,+b: U32,+k: Nat,e: {U32.to_nat(b) == k : Nat},ok: {U32.is_le(x,b) == True{} : Bool}) -> N.lt(U32.to_nat(x),1n+k):
  N.lt_of_le_of_lt(U32.to_nat(x),k,1n+k,(%e : N.le(U32.to_nat(x),_); %L.u32_is_le_nat(x,b) : {_ == True{} : Bool}; ok),N.lt_succ_self(k))

def clock(+h: U32,+m: U32,+s: U32,+n: U32,+v: {Fields.rest(h,m,s,n) == True{} : Bool}) ->
  C.Clock<C.seconds(h,m,s),h,m,s,Nat.mul(Nat.mul(24n,60n),60n)>:
  +a = Bool.and(Fields.mm(s),Fields.ns(n))
  +b = Bool.and(Fields.mm(m),a)
  +tail = V.and.right(Fields.hh(h),b,v)
  +last = V.and.right(Fields.mm(m),a,tail)
  C.clock(h,m,s,time_limit(h,23,23n,{==},V.and.left(Fields.hh(h),b,v)),
    time_limit(m,59,59n,{==},V.and.left(Fields.mm(m),a,tail)),time_limit(s,59,59n,{==},V.and.left(Fields.mm(s),Fields.ns(n),last)))

def roundtrip(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+n: U32,
  +valid: {T.DateTime.valid(T.DateTime{T.Date{y,m,d},h,mi,s,n}) == True{} : Bool}) ->
  {T.DateTime.of_instant(T.DateTime.to_instant(T.DateTime{T.Date{y,m,d},h,mi,s,n})) == Some{T.DateTime{T.Date{y,m,d},h,mi,s,n}} : Maybe<&2,T.DateTime>}:
  +date : T.Date = T.Date{y,m,d}
  +a = T.Date.valid(date)
  +b = Fields.rest(h,mi,s,n)
  bridge(date,h,mi,s,n,Nat.mul(Nat.mul(24n,60n),60n),clock_bounds(Nat.mul(Nat.mul(24n,60n),60n),C.day_nat(),B.day_positive(),B.day_bound()),
    Civil.days(y,m,d,V.and.left(a,b,valid)),clock(h,mi,s,n,V.and.right(a,b,valid)))
