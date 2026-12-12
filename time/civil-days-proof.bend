import Base
import ./pure.bend as T
import ./civil-date-proof.bend as D
import ./civil-year-proof.bend as Y
import ./civil-epoch-proof.bend as Epoch
import ./civil-roundtrip-proof.bend as Round
import ./civil-range-proof.bend as R
import ./civil-boundaries-proof.bend as Limits
import ./civil-capacity-proof.bend as Capacity
import ./civil-literals-proof.bend as Lit
import ./civil-decode-proof.bend as Dec
import ./civil-era-decode-proof.bend as E
import ./civil-normalize-proof.bend as Shift
import ./civil-month-proof.bend as M
import ./civil-valid-proof.bend as V
import ./duration-carry-proof.bend as A
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Admitted<-z: U32,-lower: U32,-upper: U32> is Data:
  Admitted{low: {I.I64.is_ge(T.i64(z),T.i64(lower)) == True{} : Bool},high: {I.I64.is_le(T.i64(z),T.i64(upper)) == True{} : Bool}}

def admitted(+z: U32,+lower: U32,+upper: U32,lo: N.le(U32.to_nat(lower),U32.to_nat(z)),hi: N.le(U32.to_nat(z),U32.to_nat(upper))) ->
  Admitted<z,lower,upper>:
  a : {I.I64.is_ge(T.i64(z),T.i64(lower)) == True{} : Bool} =
    (%Equal.sym(Cmp,I.I64.cmp(T.i64(z),T.i64(lower)),U32.cmp(z,lower),Epoch.widened(z,lower)) : {Cmp.is_ge(_) == True{} : Bool};
     %Equal.sym(Bool,U32.is_ge(z,lower),Nat.is_le(U32.to_nat(lower),U32.to_nat(z)),L.u32_ge_le(z,lower)) : {_ == True{} : Bool}; lo)
  b : {I.I64.is_le(T.i64(z),T.i64(upper)) == True{} : Bool} =
    (%Equal.sym(Cmp,I.I64.cmp(T.i64(z),T.i64(upper)),U32.cmp(z,upper),Epoch.widened(z,upper)) : {Cmp.is_le(_) == True{} : Bool};
     %Equal.sym(Bool,U32.is_le(z,upper),Nat.is_le(U32.to_nat(z),U32.to_nat(upper)),L.u32_is_le_nat(z,upper)) : {_ == True{} : Bool}; hi)
  Admitted{a,b}

def model_range(+y: U32,+m: U32,+d: U32,+base: Nat,+year: Nat,+year_eq: {Y.start(399n) == year : Nat},
  lo: N.le(R.first(year),base),v: D.Valid<y,m,d>,era_nat: {146097n == base : Nat},
  result: E.Decoded<D.era.year(U32.to_nat(y),U32.to_nat(m)),D.doe(U32.to_nat(y),U32.to_nat(m),U32.to_nat(d))>) ->
  +Sigma<N.le(R.first(year),Round.projected(base,y,m,d)),_ => N.le(Round.projected(base,y,m,d),A.pack(base,25n,R.last(year)))>:
  D.Valid{+hy,+ml,+mh,+mp,_,+day} = v
  E.Decoded{within,_} = result
  +a = U32.to_nat(y)
  +b = U32.to_nat(m)
  +c = U32.to_nat(d)
  +era = D.era(a,b)
  +rem = D.doe(a,b,c)
  +zb : N.lt(rem,base) = (%era_nat : N.lt(rem,_); within)
  +eh = N.le_of_lt_succ(era,25n,D.bounds.era(a,b,hy))
  +doy = M.total.bound(V.model(b),D.model.day(d),T.Date.is_leap(y),mp,day)
  (R.min.within(a,b,c,era,rem,base,year,year_eq,{==},{==},ml,Shift.normalize(b,ml,mh),lo),
   R.max.within(Nat.is_lt(era,25n),base,a,b,c,T.Date.is_leap(y),year,year_eq,{==},eh,zb,hy,doy,day,Shift.normalize(b,ml,mh),Limits.pack.top()))

def word_bounds(+z: U32,+n: Nat,+base: Nat,+year: Nat,
  low: {U32.to_nat(146037) == R.first(year) : Nat},high: {U32.to_nat(3798461) == A.pack(base,25n,R.last(year)) : Nat},
  +e: {U32.to_nat(z) == n : Nat},bounds: +Sigma<N.le(R.first(year),n),_ => N.le(n,A.pack(base,25n,R.last(year)))>) -> Admitted<z,146037,3798461>:
  (lo,hi) = bounds
  admitted(z,146037,3798461,
    (%Equal.sym(Nat,U32.to_nat(146037),R.first(year),low) : N.le(_,U32.to_nat(z));
     %Equal.sym(Nat,U32.to_nat(z),n,e) : N.le(R.first(year),_); lo),
    (%Equal.sym(Nat,U32.to_nat(3798461),A.pack(base,25n,R.last(year)),high) : N.le(U32.to_nat(z),_);
     %Equal.sym(Nat,U32.to_nat(z),n,e) : N.le(_,A.pack(base,25n,R.last(year))); hi))

def guard(+y: U32,+m: U32,+d: U32,+base: Nat,+u: Nat,+cap: Nat,+year: Nat,+year_eq: {Y.start(399n) == year : Nat},
  +config: Round.Settings<base,u,cap>,+v: D.Valid<y,m,d>) -> Admitted<T.Date.to_z(T.Date{y,m,d}),146037,3798461>:
  Round.Settings{_,_,eb,era_nat,_,cs,_} = config
  +z = T.Date.to_z(T.Date{y,m,d})
  +n = Round.projected(base,y,m,d)
  +low = Limits.lower(base,year,u,cap,config,year_eq)
  +high = Limits.upper(base,year,u,cap,config,year_eq)
  +wfit : N.le(R.first(year),base) =
    (%low : N.le(_,base);
     %eb : N.le(U32.to_nat(146037),_);
     %L.u32_is_le_nat(146037,146097) : {_ == True{} : Bool}; {==})
  +e = Round.encode(y,m,d,base,u,cap,config,v)
  word_bounds(z,n,base,year,low,high,e,model_range(y,m,d,base,year,year_eq,wfit,v,era_nat,D.date.era(y,m,d,v,cs)))

def join(+date: T.Date,+z: U32,shape: {T.Date.to_z(date) == z : U32},valid: Admitted<z,146037,3798461>,
  inverse: {T.Date.of_z(z) == date : T.Date}) -> {T.Date.of_days(T.Date.to_days(date)) == Some{date} : Maybe<&2,T.Date>}:
  Admitted{lo,hi} = valid
  Epoch.bridge(date,z,date,shape,lo,hi,inverse)

def round(+y: U32,+m: U32,+d: U32,+base: Nat,+u: Nat,+cap: Nat,+year: Nat,year_eq: {Y.start(399n) == year : Nat},
  +config: Round.Settings<base,u,cap>,valid: {T.Date.valid(T.Date{y,m,d}) == True{} : Bool}) ->
  {T.Date.of_days(T.Date.to_days(T.Date{y,m,d})) == Some{T.Date{y,m,d}} : Maybe<&2,T.Date>}:
  +v = D.valid(y,m,d,valid)
  +date : T.Date = T.Date{y,m,d}
  +z = T.Date.to_z(date)
  join(date,z,{==},guard(y,m,d,base,u,cap,year,year_eq,config,v),Round.round.z(y,m,d,base,u,cap,config,v))

def settings() -> Round.Settings<146097n,L.pow2(18n),L.pow2(32n)>:
  Round.Settings{Capacity.default(),{==},Lit.word.n146097(),{==},{==},Lit.constants(),
    Dec.YearDivisors{{==},Lit.word.n36524(),Lit.word.n146096()}}

def days(+y: U32,+m: U32,+d: U32,h: {T.Date.valid(T.Date{y,m,d}) == True{} : Bool}) ->
  {T.Date.of_days(T.Date.to_days(T.Date{y,m,d})) == Some{T.Date{y,m,d}} : Maybe<&2,T.Date>}:
  round(y,m,d,146097n,L.pow2(18n),L.pow2(32n),Y.start(399n),{==},settings(),h)
