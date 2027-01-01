import Base
import ./pure.bend as T
import ./civil-word-proof.bend as W
import ./civil-month-word-proof.bend as MW
import ./civil-quotient-proof.bend as Q
import ./civil-year-proof.bend as Y
import ./civil-z-word-proof.bend as Z
import ./duration-carry-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def encoded(+base: Nat,+era: Nat,+yoe: Nat,+doy: Nat) -> Nat: A.pack(base,era,Nat.add(Y.start(yoe),doy))

def before.century(+base: Nat,+y: Nat) -> Nat: Nat.add(Nat.add(base,Nat.mul(y,365n)),Nat.div(y,4n))

def assembly(+base: Nat,+y: Nat,+d: Nat,h: N.le(Nat.div(y,100n),Nat.add(Nat.mul(y,365n),Nat.div(y,4n)))) ->
  {Nat.add(Nat.sub(before.century(base,y),Nat.div(y,100n)),d) == Nat.add(Nat.add(Y.start(y),d),base) : Nat}:
  +x = Nat.mul(y,365n)
  +a = Nat.div(y,4n)
  +c = Nat.div(y,100n)
  +n = Nat.add(x,a)
  +pre = before.century(base,y)
  +mid = Nat.add(n,base)
  +s = Nat.sub(pre,c)
  +ys = Y.start(y)
  +e = Equal.trans(Nat,pre,Nat.add(base,n),mid,N.add_assoc(base,x,a),N.add_comm(base,n))
  +f = Equal.trans(Nat,s,Nat.sub(mid,c),Nat.add(ys,base),Equal.cong(Nat,Nat,v => Nat.sub(v,c),pre,mid,e),Y.sub.plus(n,c,base,h))
  Equal.trans(Nat,Nat.add(s,d),Nat.add(Nat.add(ys,base),d),Nat.add(Nat.add(ys,d),base),Y.add.left(d,s,Nat.add(ys,base),f),A.swap_tail(ys,base,d))

def month.day(+mp: U32,+day: U32,+m: Nat,+d: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},em: {U32.to_nat(mp) == m : Nat},ed: {U32.to_nat(day) == Nat.add(d,1n) : Nat},
  mf: N.lt(Nat.mul(153n,m),cap),ma: N.lt(Nat.add(Nat.mul(153n,m),2n),cap),df: N.lt(Nat.add(Q.start(m),Nat.add(d,1n)),cap)) ->
  {U32.to_nat(((153 * mp + 2) / 5 + day - 1 : U32)) == Nat.add(Q.start(m),d) : Nat}:
  +a = ((153 * mp + 2) / 5 : U32)
  +w = U32.add(a,day)
  +n = Q.start(m)
  +s = Nat.add(n,Nat.add(d,1n))
  +v = Nat.add(n,d)
  +same = N.add_assoc_sym(n,d,1n)
  +h = N.le_add_left(1n,v)
  +under : N.le(1n,s) = (%Equal.sym(Nat,s,Nat.add(v,1n),same) : N.le(1n,_); h)
  +ea = MW.start(mp,m,cap,ec,em,mf,ma)
  +ew = W.add(a,day,n,Nat.add(d,1n),cap,ec,ea,ed,df)
  Equal.trans(Nat,U32.to_nat(U32.sub(w,1)),Nat.sub(s,1n),v,W.sub(w,1,s,1n,ew,{==},under),
    Equal.trans(Nat,Nat.sub(s,1n),Nat.sub(Nat.add(v,1n),1n),v,Equal.cong(Nat,Nat,t => Nat.sub(t,1n),s,Nat.add(v,1n),same),N.add_sub_cancel(v,1n)))

type Fits<-base: Nat,-era: Nat,-y: Nat,-doy: Nat,-cap: Nat> is Data:
  Fits{era_product: N.lt(Nat.mul(era,base),cap), year_product: N.lt(Nat.mul(y,365n),cap),
    sum_y: N.lt(Nat.add(Nat.mul(era,base),Nat.mul(y,365n)),cap), sum_q: N.lt(before.century(Nat.mul(era,base),y),cap),
    year_nonnegative: N.le(Nat.div(y,100n),Nat.add(Nat.mul(y,365n),Nat.div(y,4n))),
    final: N.lt(Nat.add(Nat.sub(before.century(Nat.mul(era,base),y),Nat.div(y,100n)),doy),cap)}

def core(+eraW: U32,+yrW: U32,+doyW: U32,+base: Nat,+era: Nat,+yr: Nat,+doy: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},
  era_val: {U32.to_nat(146097) == base : Nat},era_eq: {U32.to_nat(eraW) == era : Nat},+yr_eq: {U32.to_nat(yrW) == yr : Nat},doy_eq: {U32.to_nat(doyW) == doy : Nat},
  fits: Fits<base,era,yr,doy,cap>) ->
  {U32.to_nat((eraW * 146097 + yrW * 365 + yrW / 4 - yrW / 100 + doyW : U32)) == encoded(base,era,yr,doy) : Nat}:
  Fits{ef,yf,sy,sq,+yno,ff} = fits
  +h = Nat.mul(era,base)
  +n = Nat.mul(yr,365n)
  +q = Nat.div(yr,4n)
  +c = Nat.div(yr,100n)
  +a = U32.mul(eraW,146097)
  +b = U32.mul(yrW,365)
  +f = U32.div(yrW,4)
  +g = U32.div(yrW,100)
  +p = U32.add(a,b)
  +s = U32.add(p,f)
  +t = U32.sub(s,g)
  +ea = W.mul(eraW,146097,era,base,cap,ec,era_eq,era_val,ef)
  +eb = W.mul(yrW,365,yr,365n,cap,ec,yr_eq,{==},yf)
  +ep = W.add(a,b,h,n,cap,ec,ea,eb,sy)
  +es = W.add(p,f,Nat.add(h,n),q,cap,ec,ep,W.div(yrW,4,yr,4n,yr_eq,{==},{==}),sq)
  +under : N.le(c,before.century(h,yr)) = (%N.add_assoc_sym(h,n,q) : N.le(c,_);
    N.le_trans(c,Nat.add(n,q),Nat.add(h,Nat.add(n,q)),yno,N.le_add_left(Nat.add(n,q),h)))
  +et = W.sub(s,g,before.century(h,yr),c,es,W.div(yrW,100,yr,100n,yr_eq,{==},{==}),under)
  +value = Nat.add(Nat.sub(before.century(h,yr),c),doy)
  +middle = Nat.add(Nat.add(Y.start(yr),doy),h)
  +out = encoded(base,era,yr,doy)
  Equal.trans(Nat,U32.to_nat(U32.add(t,doyW)),value,out,W.add(t,doyW,Nat.sub(before.century(h,yr),c),doy,cap,ec,et,doy_eq,ff),
    Equal.trans(Nat,value,middle,out,assembly(h,yr,doy,yno),Y.add.right(Nat.add(Y.start(yr),doy),h,Nat.mul(base,era),N.mul_comm(era,base))))

def at.split(+y: U32,+m: U32,+d: U32,+base: Nat,+era: Nat,+yr: Nat,+mo: Nat,+day0: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},
  eb: {U32.to_nat(146097) == base : Nat},em: {U32.to_nat(m) == mo : Nat},ed: {U32.to_nat(d) == Nat.add(day0,1n) : Nat},
  mf: N.lt(Nat.mul(153n,mo),cap),ma: N.lt(Nat.add(Nat.mul(153n,mo),2n),cap),df: N.lt(Nat.add(Q.start(mo),Nat.add(day0,1n)),cap),
  fits: Fits<base,era,yr,Nat.add(Q.start(mo),day0),cap>,
  packed: +Sigma<{U32.to_nat(U32.div(y,400)) == era : Nat},_ => {U32.to_nat((y - y / 400 * 400 : U32)) == yr : Nat}>) ->
  {U32.to_nat(T.Date.to_z.at(y,m,d)) == encoded(base,era,yr,Nat.add(Q.start(mo),day0)) : Nat}:
  (ee,ey) = packed
  +doy = ((153 * m + 2) / 5 + d - 1 : U32)
  core(U32.div(y,400),(y - y / 400 * 400 : U32),doy,base,era,yr,Nat.add(Q.start(mo),day0),cap,ec,eb,ee,ey,
    month.day(m,d,mo,day0,cap,ec,em,ed,mf,ma,df),fits)

def at(+y: U32,+m: U32,+d: U32,+base: Nat,+era: Nat,+yr: Nat,+mo: Nat,+day0: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},
  eb: {U32.to_nat(146097) == base : Nat},ey: {U32.to_nat(y) == A.pack(400n,era,yr) : Nat},em: {U32.to_nat(m) == mo : Nat},ed: {U32.to_nat(d) == Nat.add(day0,1n) : Nat},
  within: N.lt(yr,400n),sy: N.lt(Nat.mul(era,400n),cap),mf: N.lt(Nat.mul(153n,mo),cap),ma: N.lt(Nat.add(Nat.mul(153n,mo),2n),cap),
  df: N.lt(Nat.add(Q.start(mo),Nat.add(day0,1n)),cap),fits: Fits<base,era,yr,Nat.add(Q.start(mo),day0),cap>) ->
  {U32.to_nat(T.Date.to_z.at(y,m,d)) == encoded(base,era,yr,Nat.add(Q.start(mo),day0)) : Nat}:
  at.split(y,m,d,base,era,yr,mo,day0,cap,ec,eb,em,ed,mf,ma,df,fits,Z.split(y,400,400n,era,yr,cap,ec,{==},{==},sy,ey,within))
