import Base
import ../lemmas/word-arithmetic-proof.bend as Ring
import ./timestamp-clock-pack-proof.bend as P
import ./timestamp-products-proof.bend as R
import ./civil-capacity-proof.bend as C
import ./civil-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def seconds(+h: U32,+m: U32,+s: U32) -> U32:
  U32.add(U32.add(U32.mul(h,3600),U32.mul(m,60)),s)

def by_minute(+h: U32,+m: U32,+s: U32) -> {P.word(P.word(h,m,60),s,60) == seconds(h,m,s) : U32}:
  +a = U32.mul(h,60)
  +b = U32.mul(U32.add(a,m),60)
  +c = U32.add(U32.mul(a,60),U32.mul(m,60))
  +d = U32.add(U32.mul(h,3600),U32.mul(m,60))
  Equal.cong(U32,U32,v => U32.add(v,s),b,d,Equal.trans(U32,b,c,d,R.distrib32(a,m,60),
    Equal.cong(U32,U32,v => U32.add(v,U32.mul(m,60)),U32.mul(a,60),U32.mul(h,3600),R.assoc32(h,60,60))))

def by_hour(+h: U32,+m: U32,+s: U32) -> {seconds(h,m,s) == P.word(h,P.word(m,s,60),3600) : U32}:
  Ring.u32_assoc(U32.mul(h,3600),U32.mul(m,60),s)

def pack_limit(+a: Nat,+b: Nat,+out: Nat,e: {Nat.mul(a,b) == out : Nat},+x: Nat,h: N.lt(x,Nat.mul(a,b))) -> N.lt(x,out):
  %e : N.lt(x,_)
  h

def factors(+x: Nat,+y: Nat,+n: Nat,+m: Nat,+k: Nat,h: N.le(x,L.pow2(n)),j: N.le(y,L.pow2(m)),e: {Nat.add(n,m) == k : Nat}) ->
  N.le(Nat.mul(x,y),L.pow2(k)):
  %Equal.sym(Nat,L.pow2(k),Nat.mul(L.pow2(n),L.pow2(m)),C.power.add.at(n,m,k,e)) : N.le(Nat.mul(x,y),_)
  N.mul_le_mul(x,y,L.pow2(n),L.pow2(m),h,j)

def budget(+h: Nat,+m: Nat,hh: N.le(h,L.pow2(5n)),+hm: N.le(m,L.pow2(6n))) -> N.lt(Nat.mul(Nat.mul(h,m),m),L.pow2(32n)):
  +s = Nat.mul(Nat.mul(h,m),m)
  +le = factors(Nat.mul(h,m),m,11n,6n,17n,factors(h,m,5n,6n,11n,hh,hm,{==}),hm,{==})
  N.lt_of_le_of_lt(s,L.pow2(17n),L.pow2(32n),le,N.lt_of_le_of_lt(L.pow2(17n),L.pow2(31n),L.pow2(32n),
    C.power.grow.to(17n,14n,31n,{==}),C.power.strict(31n,32n,{==})))

def pack_fits(+x: Nat,+limit: Nat,+cap: Nat,small: N.lt(x,limit),wide: N.lt(limit,cap)) -> N.lt(x,cap):
  N.lt_trans(x,limit,cap,small,wide)

type Clock<-x: U32,-h: U32,-m: U32,-s: U32,-limit: Nat> is Data:
  Clock{hour: {U32.div(x,3600) == h : U32}, minute: {U32.mod(U32.div(x,60),60) == m : U32}, second: {U32.mod(x,60) == s : U32},
    bound: N.lt(U32.to_nat(x),limit)}

def finish(+x: U32,+h: U32,+m: U32,+s: U32,+q: U32,+r: U32,+limit: Nat,
  a: P.Split<x,h,r,3600>,b: P.Split<q,h,m,60>,c: P.Split<x,q,s,60>,lt: N.lt(U32.to_nat(x),limit)) -> Clock<x,h,m,s,limit>:
  P.Split{eh,_} = a
  P.Split{_,em} = b
  P.Split{eq,es} = c
  Clock{eh,Equal.trans(U32,U32.mod(U32.div(x,60),60),U32.mod(q,60),m,Equal.cong(U32,U32,v => U32.mod(v,60),U32.div(x,60),q,eq),em),es,lt}

def hour_value(+x: U32,+h: U32,+r: U32,+a: Nat,+b: Nat,+u: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},
  hnat: {U32.to_nat(h) == a : Nat},rnat: {U32.to_nat(r) == b : Nat},unit: {U32.to_nat(3600) == u : Nat},
  eq: {x == P.word(h,r,3600) : U32},fit: N.lt(P.natural(a,b,u),cap)) -> {U32.to_nat(x) == P.natural(a,b,u) : Nat}:
  %Equal.sym(U32,x,P.word(h,r,3600),eq) : {U32.to_nat(_) == P.natural(a,b,u) : Nat}
  P.value(h,r,3600,a,b,u,cap,ec,hnat,rnat,unit,fit)

def positive_product(+a: Nat,+b: Nat,h: N.lt(0n,a),j: N.lt(0n,b)) -> N.lt(0n,Nat.mul(a,b)):
  N.lt_of_succ_le(0n,Nat.mul(a,b),N.mul_le_mul(1n,1n,a,b,N.succ_le_of_lt(0n,a,h),N.succ_le_of_lt(0n,b,j)))

def prove(+h: U32,+m: U32,+s: U32,+u: Nat,+day: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},
  +u60: {U32.to_nat(60) == u : Nat},+p: N.lt(0n,u),+u3600: {U32.to_nat(3600) == Nat.mul(u,u) : Nat},
  +day1: {Nat.mul(Nat.mul(24n,u),u) == day : Nat},+day2: {Nat.mul(24n,Nat.mul(u,u)) == day : Nat},
  +b1: N.lt(Nat.mul(24n,u),cap),+b2: N.lt(Nat.mul(u,u),cap),+big: N.lt(day,cap),
  +hh: N.lt(U32.to_nat(h),24n),+hm: N.lt(U32.to_nat(m),u),+hs: N.lt(U32.to_nat(s),u)) -> Clock<seconds(h,m,s),h,m,s,day>:
  +a = U32.to_nat(h)
  +b = U32.to_nat(m)
  +c = U32.to_nat(s)
  +q = P.word(h,m,60)
  +r = P.word(m,s,60)
  +x = seconds(h,m,s)
  +nq = P.natural(a,b,u)
  +nr = P.natural(b,c,u)
  +nx = P.natural(nq,c,u)
  +ny = P.natural(a,nr,Nat.mul(u,u))
  +qh = P.bound(a,b,u,24n,hh,hm)
  +rh = P.bound(b,c,u,u,hm,hs)
  +x1 = pack_limit(Nat.mul(24n,u),u,day,day1,nx,P.bound(nq,c,u,Nat.mul(24n,u),qh,hs))
  +x2 = pack_limit(24n,Nat.mul(u,u),day,day2,ny,P.bound(a,nr,Nat.mul(u,u),24n,hh,rh))
  +qe = P.value(h,m,60,a,b,u,cap,ec,{==},{==},u60,pack_fits(nq,Nat.mul(24n,u),cap,qh,b1))
  +re = P.value(m,s,60,b,c,u,cap,ec,{==},{==},u60,pack_fits(nr,Nat.mul(u,u),cap,rh,b2))
  +xe : {U32.to_nat(x) == nx : Nat} =
    (%by_minute(h,m,s) : {U32.to_nat(_) == nx : Nat};
     P.value(q,s,60,nq,c,u,cap,ec,qe,{==},u60,pack_fits(nx,day,cap,x1,big)))
  +ye = hour_value(x,h,r,a,nr,Nat.mul(u,u),cap,ec,{==},re,u3600,by_hour(h,m,s),pack_fits(ny,day,cap,x2,big))
  +hp = positive_product(u,u,p,p)
  finish(x,h,m,s,q,r,day,
    P.split(x,h,r,3600,ny,a,nr,Nat.mul(u,u),ye,{==},re,u3600,{==},hp,rh),
    P.split(q,h,m,60,nq,a,b,u,qe,{==},{==},u60,{==},p,hm),
    P.split(x,q,s,60,nx,nq,c,u,xe,qe,{==},u60,{==},p,hs),
    (%Equal.sym(Nat,U32.to_nat(x),nx,xe) : N.lt(_,day); x1))

def lift32(+a: Nat,+b: Nat,+n: Nat,+m: Nat,+k: Nat,+d: Nat,ha: N.le(a,L.pow2(n)),hb: N.le(b,L.pow2(m)),
  sum: {Nat.add(n,m) == k : Nat},gap: {Nat.add(d,k) == 31n : Nat}) -> N.lt(Nat.mul(a,b),L.pow2(32n)):
  N.lt_of_le_of_lt(Nat.mul(a,b),L.pow2(k),L.pow2(32n),factors(a,b,n,m,k,ha,hb,sum),
    N.lt_of_le_of_lt(L.pow2(k),L.pow2(31n),L.pow2(32n),C.power.grow.to(k,d,31n,gap),C.power.strict(31n,32n,{==})))

def minute_fits() -> N.lt(Nat.mul(24n,60n),L.pow2(32n)):
  lift32(24n,60n,5n,6n,11n,20n,{==},{==},{==},{==})

def hour_fits() -> N.lt(Nat.mul(60n,60n),L.pow2(32n)):
  lift32(60n,60n,6n,6n,12n,19n,{==},{==},{==},{==})

def product_word(+a: U32,+b: U32,+out: U32,+x: Nat,+y: Nat,+p: Nat,ep: {p == L.pow2(32n) : Nat},
  ex: {U32.to_nat(a) == x : Nat},ey: {U32.to_nat(b) == y : Nat},eq: {U32.mul(a,b) == out : U32},h: N.lt(Nat.mul(x,y),p)) ->
  {U32.to_nat(out) == Nat.mul(x,y) : Nat}:
  %eq : {U32.to_nat(_) == Nat.mul(x,y) : Nat}
  W.mul(a,b,x,y,p,ep,ex,ey,h)

def hour_nat() -> {U32.to_nat(3600) == Nat.mul(60n,60n) : Nat}:
  product_word(60,60,3600,60n,60n,L.pow2(32n),{==},{==},{==},{==},hour_fits())

def day_nat() -> {U32.to_nat(86400) == Nat.mul(Nat.mul(24n,60n),60n) : Nat}:
  product_word(1440,60,86400,Nat.mul(24n,60n),60n,L.pow2(32n),{==},
    product_word(24,60,1440,24n,60n,L.pow2(32n),{==},{==},{==},{==},minute_fits()),{==},{==},budget(24n,60n,{==},{==}))

def clock(+h: U32,+m: U32,+s: U32,hh: N.lt(U32.to_nat(h),24n),hm: N.lt(U32.to_nat(m),60n),hs: N.lt(U32.to_nat(s),60n)) ->
  Clock<seconds(h,m,s),h,m,s,Nat.mul(Nat.mul(24n,60n),60n)>:
  prove(h,m,s,60n,Nat.mul(Nat.mul(24n,60n),60n),L.pow2(32n),{==},{==},{==},hour_nat(),{==},N.mul_assoc_sym(24n,60n,60n),
    minute_fits(),hour_fits(),budget(24n,60n,{==},{==}),hh,hm,hs)
