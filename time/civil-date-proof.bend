import Base
import ./pure.bend as T
import ./civil-valid-proof.bend as V
import ./civil-word-proof.bend as W
import ./civil-month-proof.bend as M
import ./civil-year-proof.bend as Y
import ./civil-quotient-proof.bend as Q
import ./duration-carry-proof.bend as A
import ./civil-layout-proof.bend as P
import ./civil-era-decode-proof.bend as E
import ./civil-leap-proof.bend as Leap
import ./civil-literals-proof.bend as Lit
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def model.day(+d: U32) -> Nat: Nat.sub(U32.to_nat(d),1n)

def day_bound(+n: Nat,+width: Nat,low: N.le(1n,n),high: N.le(n,width)) -> N.lt(Nat.sub(n,1n),width):
  +x = Nat.sub(n,1n)
  +eq = Equal.trans(Nat,1n+x,Nat.add(x,1n),n,N.add_comm(1n,x),N.sub_add_cancel(n,1n,low))
  N.lt_of_succ_le(x,width,(%Equal.sym(Nat,1n+x,n,eq) : N.le(_,width); high))

type Valid<-y: U32,-m: U32,-d: U32> is Data:
  Valid{year: N.le(U32.to_nat(y),9999n), month_low: N.le(1n,U32.to_nat(m)), month_high: N.le(U32.to_nat(m),12n),
    march_month: N.lt(V.model(U32.to_nat(m)),12n), day_positive: N.le(1n,U32.to_nat(d)),
    day: N.lt(model.day(d),M.width(V.model(U32.to_nat(m)),T.Date.is_leap(y)))}

def valid.bounds(+y: U32,+m: U32,+d: U32,h: +Sigma<N.le(1n,U32.to_nat(m)),_ => N.le(U32.to_nat(m),12n)>,
  +e: {T.Date.valid(T.Date{y,m,d}) == True{} : Bool}) -> Valid<y,m,d>:
  (+lo,+hi) = h
  +n = U32.to_nat(m)
  +low = V.day.lower(y,m,d,e)
  +same = V.count(y,m,n,{==},lo,hi)
  +upper : N.le(U32.to_nat(d),M.width(V.model(n),T.Date.is_leap(y))) = (%same : N.le(U32.to_nat(d),_); V.day.upper(y,m,d,e))
  Valid{V.date.year(y,m,d,e),lo,hi,V.model.fits(n,lo,hi),low,day_bound(U32.to_nat(d),M.width(V.model(n),T.Date.is_leap(y)),low,upper)}

def valid(+y: U32,+m: U32,+d: U32,+e: {T.Date.valid(T.Date{y,m,d}) == True{} : Bool}) -> Valid<y,m,d>:
  valid.bounds(y,m,d,V.month.window(y,m,d,e),e)

def mshift(m: Nat) -> Nat:
  match m:
    case 0n: 400n
    case 1n: 399n
    case 2n: 399n
    case 3n+r: 400n

def shifted(+y: Nat,+m: Nat) -> Nat: Nat.add(y,mshift(m))

def era(+y: Nat,+m: Nat) -> Nat: Nat.div(shifted(y,m),400n)
def era.year(+y: Nat,+m: Nat) -> Nat: Nat.mod(shifted(y,m),400n)
def doy(+m: Nat,+d: Nat) -> Nat: Nat.add(Q.start(V.model(m)),Nat.sub(d,1n))
def doe(+y: Nat,+m: Nat,+d: Nat) -> Nat: Nat.add(Y.start(era.year(y,m)),doy(m,d))
def z(+y: Nat,+m: Nat,+d: Nat) -> Nat: A.pack(146097n,era(y,m),doe(y,m,d))

def shift.upper(+y: Nat,+d: Nat,+top: Nat,hy: N.le(y,9999n),hd: N.le(d,400n),e: {Nat.add(400n,9999n) == top : Nat}) ->
  N.le(Nat.add(y,d),top):
  %e : N.le(Nat.add(y,d),_)
  %N.add_comm(d,y) : N.le(_,Nat.add(400n,9999n))
  N.add_le_add(d,y,400n,9999n,hd,hy)

def shift.bound(m: Nat,+y: Nat,h: N.le(y,9999n)) -> N.le(shifted(y,m),10399n):
  match m:
    case 0n: shift.upper(y,400n,10399n,h,{==},{==})
    case 1n: shift.upper(y,399n,10399n,h,{==},{==})
    case 2n: shift.upper(y,399n,10399n,h,{==},{==})
    case 3n+r: shift.upper(y,400n,10399n,h,{==},{==})

def era.bound.at(+n: Nat,+b: Nat,+q: Nat,+top: Nat,h: N.le(n,top),e: {Nat.mul(q,1n+b) == 1n+top : Nat}) ->
  N.lt(Nat.div(n,1n+b),q):
  Q.upper(b,n,q,(%Equal.sym(Nat,Nat.mul(q,1n+b),1n+top,e) : N.lt(n,_);
    N.lt_of_le_of_lt(n,top,1n+top,h,N.lt_succ_self(top))))

def bounds.era(+y: Nat,+m: Nat,h: N.le(y,9999n)) -> N.lt(era(y,m),26n):
  era.bound.at(shifted(y,m),399n,26n,10399n,shift.bound(m,y,h),Lit.era_capacity())

def bounds.year(+y: Nat,+m: Nat) -> N.lt(era.year(y,m),400n):
  N.mod_lt(shifted(y,m),399n)

def neq.month(m: Nat,e: {V.model(m) == 11n : Nat},h: N.le(1n,m),k: N.le(m,12n)) -> {m == 2n : Nat}:
  match m:
    case 0n: Empty.absurd({0n == 2n : Nat},V.impossible(h))
    case 1n: Empty.absurd({1n == 2n : Nat},N.lt_irrefl(11n)(%e : N.lt(_,11n); {==}))
    case 2n: {==}
    case 3n+ +r:
      Empty.absurd({3n+r == 2n : Nat},V.impossible((%e : N.le(_,9n); k)))

type LeapCase<-y: U32,-m: Nat> is Data:
  LeapCase{february: {m == 2n : Nat}, leap_year: {T.Date.is_leap(y) == True{} : Bool}}

def february(+y: U32,+m: Nat,lo: N.le(1n,m),hi: N.le(m,12n),
  h: +Sigma<{V.model(m) == 11n : Nat},_ => {T.Date.is_leap(y) == True{} : Bool}>) -> LeapCase<y,m>:
  (e,p) = h
  LeapCase{neq.month(m,e,lo,hi),p}

def at.leap(+y: U32,+m: Nat,+day: Nat,lo: N.le(1n,m),hi: N.le(m,12n),mp: N.lt(V.model(m),12n),
  hd: N.lt(Nat.sub(day,1n),M.width(V.model(m),T.Date.is_leap(y))),e: {doy(m,day) == 365n : Nat}) -> LeapCase<y,m>:
  february(y,m,lo,hi,M.exceptional.end(V.model(m),T.Date.is_leap(y),Nat.sub(day,1n),mp,hd,e))

def feb.shifted(+y: Nat,+m: Nat,e: {m == 2n : Nat}) -> {Nat.add(y,399n) == A.pack(400n,era(y,m),era.year(y,m)) : Nat}:
  %Equal.sym(Nat,m,2n,e) : {Nat.add(y,399n) == A.pack(400n,era(y,_),era.year(y,_)) : Nat}
  P.unpack(Nat.add(y,399n),399n)

def leap.quad(+y: U32,+m: Nat,h: LeapCase<y,m>) -> {Nat.mod(era.year(U32.to_nat(y),m),4n) == 3n : Nat}:
  LeapCase{ef,lp} = h
  +n = U32.to_nat(y)
  Leap.march.quad(y,era(n,m),era.year(n,m),lp,feb.shifted(n,m,ef))

def leap.end(+y: U32,+m: Nat,h: LeapCase<y,m>,q: {Nat.div(Nat.mod(era.year(U32.to_nat(y),m),100n),4n) == 24n : Nat}) ->
  {Nat.div(era.year(U32.to_nat(y),m),100n) == 3n : Nat}:
  LeapCase{ef,lp} = h
  +n = U32.to_nat(y)
  Leap.march.end(y,era(n,m),era.year(n,m),lp,feb.shifted(n,m,ef),q,bounds.year(n,m))

def date.era(+y: U32,+m: U32,+d: U32,h: Valid<y,m,d>,cs: E.Constants) ->
  E.Decoded<era.year(U32.to_nat(y),U32.to_nat(m)),doe(U32.to_nat(y),U32.to_nat(m),U32.to_nat(d))>:
  Valid{_,+lo,+hi,+mp,_,+hd} = h
  +yr = U32.to_nat(y)
  +mo = U32.to_nat(m)
  +day = U32.to_nat(d)
  +yy = era.year(yr,mo)
  E.compose(yy,doy(mo,day),doe(yr,mo,day),P.parts(yy,bounds.year(yr,mo)),M.total.bound(V.model(mo),Nat.sub(day,1n),T.Date.is_leap(y),mp,hd),cs,
    e => leap.quad(y,mo,at.leap(y,mo,day,lo,hi,mp,hd,e)),
    e => q => leap.end(y,mo,at.leap(y,mo,day,lo,hi,mp,hd,e),q),{==})
