import Base
import ./pure.bend as T
import ./civil-word-proof.bend as W
import ./civil-year-proof.bend as Y
import ./duration-carry-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def times(+a: Nat,+b: Nat,+c: Nat) -> N.le(Nat.mul(a,b),Nat.add(Nat.mul(a,b),c)):
  N.le_add_right(Nat.mul(a,b),c)

def packed.left(+b: Nat,+era: Nat,+rem: Nat) -> {A.pack(b,era,rem) == Nat.add(Nat.mul(era,b),rem) : Nat}:
  Equal.sym(Nat,Nat.add(Nat.mul(era,b),rem),A.pack(b,era,rem),Y.ordered.pack(b,era,rem))

def split(+w: U32,+scale: U32,+b: Nat,+era: Nat,+rem: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},
  +scale_eq: {U32.to_nat(scale) == b : Nat},+pos: N.lt(0n,b),fit: N.lt(Nat.mul(era,b),cap),
  +value: {U32.to_nat(w) == A.pack(b,era,rem) : Nat},within: N.lt(rem,b)) ->
  +Sigma<{U32.to_nat(U32.div(w,scale)) == era : Nat},_ => {U32.to_nat((w - w / scale * scale : U32)) == rem : Nat}>:
  +whole = A.pack(b,era,rem)
  +prod = Nat.mul(era,b)
  +eq = Equal.trans(Nat,U32.to_nat(U32.div(w,scale)),Nat.div(whole,b),era,W.div(w,scale,whole,b,value,scale_eq,pos),A.quotient(b,era,rem,within))
  +other = Nat.add(prod,rem)
  +word = U32.mul(U32.div(w,scale),scale)
  +ep = W.mul(U32.div(w,scale),scale,era,b,cap,ec,eq,scale_eq,fit)
  +lhs = Equal.trans(Nat,U32.to_nat(w),whole,other,value,packed.left(b,era,rem))
  +sub = W.sub(w,word,other,prod,lhs,ep,times(era,b,rem))
  (eq,Equal.trans(Nat,U32.to_nat(U32.sub(w,word)),Nat.sub(other,prod),rem,sub,N.add_sub_cancel_left(prod,rem)))

def residual(+w: U32,+u: U32,+year: Nat,+d: Nat,ew: {U32.to_nat(w) == Nat.add(Y.start(year),d) : Nat},
  start: {U32.to_nat((365 * u + u / 4 - u / 100 : U32)) == Y.start(year) : Nat}) ->
  {U32.to_nat((w - (365 * u + u / 4 - u / 100) : U32)) == d : Nat}:
  +v = Y.start(year)
  +o = Nat.add(v,d)
  +a = (365 * u + u / 4 - u / 100 : U32)
  Equal.trans(Nat,U32.to_nat(U32.sub(w,a)),Nat.sub(o,v),d,W.sub(w,a,o,v,ew,start,N.le_add_right(v,d)),N.add_sub_cancel_left(v,d))


def era_part(+z: U32) -> U32: U32.div(z,146097)
def doe_part(+z: U32) -> U32: (z - era_part(z) * 146097 : U32)
def yoe_part(+z: U32) -> U32:
  +d = doe_part(z)
  ((d - d / 1460 + d / 36524 - d / 146096) / 365 : U32)
def doy_part(+z: U32) -> U32:
  +u = yoe_part(z)
  (doe_part(z) - (365 * u + u / 4 - u / 100) : U32)
def month_part(+z: U32) -> U32: ((5 * doy_part(z) + 2) / 153 : U32)
def year_part(+z: U32) -> U32: (yoe_part(z) + era_part(z) * 400 : U32)
def day_part(+z: U32) -> U32: (doy_part(z) - (153 * month_part(z) + 2) / 5 + 1 : U32)

def from_parts(+z: U32,+m: Nat,+year: U32,+day: U32,+out: T.Date,
  em: {U32.to_nat(month_part(z)) == m : Nat},
  ey: {year_part(z) == year : U32},ed: {day_part(z) == day : U32},
  h: {T.Date.of_z.fin(Nat.is_lt(m,10n),year,month_part(z),day) == out : T.Date}) -> {T.Date.of_z(z) == out : T.Date}:
  +mp = month_part(z)
  +flag = W.lt(mp,10,m,10n,em,{==})
  %Equal.sym(Bool,U32.is_lt(mp,10),Nat.is_lt(m,10n),flag) : {T.Date.of_z.fin(_,year_part(z),mp,day_part(z)) == out : T.Date}
  %Equal.sym(U32,year_part(z),year,ey) : {T.Date.of_z.fin(Nat.is_lt(m,10n),_,mp,day_part(z)) == out : T.Date}
  %Equal.sym(U32,day_part(z),day,ed) : {T.Date.of_z.fin(Nat.is_lt(m,10n),year,mp,_) == out : T.Date}
  h
