import Base
import ./pure.bend as T
import ./civil-budget-proof.bend as B
import ./civil-date-proof.bend as D
import ./civil-decode-proof.bend as Dec
import ./civil-encode-proof.bend as Enc
import ./civil-era-decode-proof.bend as E
import ./civil-layout-proof.bend as P
import ./civil-month-proof.bend as M
import ./civil-normalize-proof.bend as Shift
import ./civil-quotient-proof.bend as Q
import ./civil-valid-proof.bend as V
import ./civil-year-proof.bend as Y
import ./civil-z-word-proof.bend as Z
import ./duration-carry-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Settings<-base: Nat,-u: Nat,-cap: Nat> is Data:
  Settings{size: B.Size<base,u,cap>, word_cap: {cap == L.pow2(32n) : Nat},
    era_word: {U32.to_nat(146097) == base : Nat}, era_nat: {146097n == base : Nat},
    pos: N.lt(0n,base), era_constants: E.Constants, divisors: Dec.YearDivisors}

def projected(+base: Nat,+y: U32,+m: U32,+d: U32) -> Nat:
  +yn = U32.to_nat(y)
  +mn = U32.to_nat(m)
  Enc.encoded(base,D.era(yn,mn),D.era.year(yn,mn),Nat.add(Q.start(V.model(mn)),D.model.day(d)))

def day1(+d: U32,h: N.le(1n,U32.to_nat(d))) -> {Nat.add(D.model.day(d),1n) == U32.to_nat(d) : Nat}:
  N.sub_add_cancel(U32.to_nat(d),1n,h)

def calendar.day(+m: Nat,+d: U32,+u: Nat,+cap: Nat,lim: N.lt(Nat.mul(32n,u),cap),small: N.le(2000n,u),h: N.le(Nat.add(Q.start(m),D.model.day(d)),365n)) ->
  N.lt(Nat.add(Q.start(m),Nat.add(D.model.day(d),1n)),cap):
  +a = Q.start(m)
  +r = D.model.day(d)
  +p = Nat.add(a,r)
  +q = Nat.add(p,1n)
  +s = Nat.add(a,Nat.add(r,1n))
  +le = N.add_le_add_right(p,365n,1n,h)
  +b = B.fit.one(u,cap,q,B.small(u,q,N.le_trans(q,366n,2000n,le,{==}),small),lim)
  %N.add_assoc(a,r,1n) : N.lt(_,cap)
  b

def shifted.fit(+u: Nat,+cap: Nat,h: N.le(Nat.mul(26n,400n),u),lim: N.lt(Nat.mul(32n,u),cap)) -> N.lt(10399n,cap):
  B.fit.one(u,cap,10399n,N.le_trans(10399n,Nat.mul(26n,400n),u,N.le_of_lt(10399n,10400n,N.lt_succ_self(10399n)),h),lim)

def encode.shift(+y: U32,+m: U32,+d: U32,+base: Nat,+u: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},eb: {U32.to_nat(146097) == base : Nat},
  +sz: B.Size<base,u,cap>,+he: N.le(D.era(U32.to_nat(y),U32.to_nat(m)),25n),day: N.le(1n,U32.to_nat(d)),
  +hd: N.le(D.doy(U32.to_nat(m),U32.to_nat(d)),365n),
  monthly: +Sigma<N.lt(Nat.mul(153n,V.model(U32.to_nat(m))),cap),_ => +Sigma<N.lt(Nat.add(Nat.mul(153n,V.model(U32.to_nat(m))),2n),cap),_ =>
    +Sigma<N.lt(Nat.mul(5n,D.doy(U32.to_nat(m),U32.to_nat(d))),cap),_ => N.lt(Nat.add(Nat.mul(5n,D.doy(U32.to_nat(m),U32.to_nat(d))),2n),cap)>>>,
  sh: Shift.Shift<U32.is_le(m,2),y,m>) -> {U32.to_nat(T.Date.to_z(T.Date{y,m,d})) == projected(base,y,m,d) : Nat}:
  B.Size{_,tiny,_,_,er,+lim} = sz
  (mult,rest) = monthly
  (added,_) = rest
  Shift.Shift{ey,em,_} = sh
  +flag = U32.is_le(m,2)
  +yn = U32.to_nat(y)
  +mn = U32.to_nat(m)
  +dn = U32.to_nat(d)
  +era = D.era(yn,mn)
  +yr = D.era.year(yn,mn)
  +z = Enc.encoded(base,era,yr,Nat.add(Q.start(V.model(mn)),D.model.day(d)))
  +hp = D.bounds.year(yn,mn)
  +e = Equal.trans(Nat,U32.to_nat(Shift.choose.year(flag,y)),D.shifted(yn,mn),A.pack(400n,era,yr),ey,P.unpack(D.shifted(yn,mn),399n))
  +a = T.Date.to_z.at(Shift.choose.year(flag,y),Shift.choose.month(flag,m),d)
  +en = Enc.at(Shift.choose.year(flag,y),Shift.choose.month(flag,m),d,base,era,yr,V.model(mn),D.model.day(d),cap,ec,eb,e,em,
    Equal.sym(Nat,Nat.add(D.model.day(d),1n),dn,day1(d,day)),hp,B.fit.one(u,cap,Nat.mul(era,400n),B.era.years(era,u,he,er),lim),mult,added,
    calendar.day(V.model(mn),d,u,cap,lim,tiny,hd),B.encoder(base,era,yr,D.doy(mn,dn),u,cap,sz,he,N.le_of_lt(yr,400n,hp),hd))
  Equal.trans(Nat,U32.to_nat(T.Date.to_z(T.Date{y,m,d})),U32.to_nat(a),z,
    Equal.cong(U32,Nat,U32.to_nat,T.Date.to_z(T.Date{y,m,d}),a,Shift.encode.flag(flag,y,m,d)),en)

def encode(+y: U32,+m: U32,+d: U32,+base: Nat,+u: Nat,+cap: Nat,settings: Settings<base,u,cap>,+v: D.Valid<y,m,d>) ->
  {U32.to_nat(T.Date.to_z(T.Date{y,m,d})) == projected(base,y,m,d) : Nat}:
  Settings{+sz,+ec,eb,_,_,_,_} = settings
  B.Size{_,tiny,_,_,er,+lim} = sz
  D.Valid{hy,_,_,+hm,day,hd} = v
  +yn = U32.to_nat(y)
  +mn = U32.to_nat(m)
  +dn = U32.to_nat(d)
  +doy = D.doy(mn,dn)
  +bound = M.total.bound(V.model(mn),D.model.day(d),T.Date.is_leap(y),hm,hd)
  encode.shift(y,m,d,base,u,cap,ec,eb,sz,N.le_of_lt_succ(D.era(yn,mn),25n,D.bounds.era(yn,mn,hy)),day,bound,
    B.small.month(V.model(mn),doy,u,cap,lim,tiny,hm,bound),Shift.shift(y,m,d,cap,ec,shifted.fit(u,cap,er,lim),v))

def decode.calendar(+z: U32,+y: U32,+m: U32,+d: U32,+base: Nat,+u: Nat,+cap: Nat,settings: Settings<base,u,cap>,v: D.Valid<y,m,d>,
  result: E.Decoded<D.era.year(U32.to_nat(y),U32.to_nat(m)),D.doe(U32.to_nat(y),U32.to_nat(m),U32.to_nat(d))>,
  ew: {U32.to_nat(z) == projected(base,y,m,d) : Nat}) -> {T.Date.of_z(z) == T.Date{y,m,d} : T.Date}:
  Settings{+sz,+ec,eb,era_nat,positive,cs,ds} = settings
  B.Size{br,tiny,_,_,_,+lim} = sz
  E.Constants{_,_,end} = cs
  D.Valid{hy,lo,hi,+mp,day,+hd} = v
  E.Decoded{+within,year_inv} = result
  +yn = U32.to_nat(y)
  +mn = U32.to_nat(m)
  +dn = U32.to_nat(d)
  +era = D.era(yn,mn)
  +year = D.era.year(yn,mn)
  +doy = D.doy(mn,dn)
  +doe = D.doe(yn,mn,dn)
  +m0 = V.model(mn)
  +d0 = D.model.day(d)
  +he = N.le_of_lt_succ(era,25n,D.bounds.era(yn,mn,hy))
  +hyear = N.le_of_lt(year,400n,D.bounds.year(yn,mn))
  +md = M.total.bound(m0,d0,T.Date.is_leap(y),mp,hd)
  +month = B.small.month(m0,doy,u,cap,lim,tiny,mp,md)
  +fit = B.fit(u,cap,Nat.mul(era,base),25n,B.era.part(era,base,u,he,br),{==},lim)
  +bounded : N.lt(doe,base) = (%era_nat : N.lt(doe,_); within)
  +split = Z.split(z,146097,base,era,doe,cap,ec,eb,positive,fit,ew,bounded)
  Dec.decode.parts(z,y,m,d,base,era,year,m0,d0,doe,cap,ec,
    Equal.sym(Nat,D.shifted(yn,mn),A.pack(400n,era,year),P.unpack(D.shifted(yn,mn),399n)),{==},day1(d,day),split,{==},year_inv,
    M.recover(m0,d0,T.Date.is_leap(y),mp,hd),ds,B.decoder(base,era,doe,year,m0,doy,u,cap,sz,he,hyear,within,end,month),Shift.normalize(mn,lo,hi))

def round.z(+y: U32,+m: U32,+d: U32,+base: Nat,+u: Nat,+cap: Nat,+settings: Settings<base,u,cap>,+v: D.Valid<y,m,d>) -> {T.Date.of_z(T.Date.to_z(T.Date{y,m,d})) == T.Date{y,m,d} : T.Date}:
  Settings{_,_,_,_,_,cs,_} = settings
  decode.calendar(T.Date.to_z(T.Date{y,m,d}),y,m,d,base,u,cap,settings,v,D.date.era(y,m,d,v,cs),encode(y,m,d,base,u,cap,settings,v))
