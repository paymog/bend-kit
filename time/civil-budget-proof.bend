import Base
import ./civil-quotient-proof.bend as Q
import ./civil-year-word-proof.bend as YW
import ./civil-encode-proof.bend as Enc
import ./civil-decode-proof.bend as Dec
import bend-mathlib@0.8.0.0/nat.bend as N

type Size<-base: Nat,-u: Nat,-cap: Nat> is Data:
  Size{base_room: N.le(base,u), small_room: N.le(2000n,u), yr_room: N.le(Nat.mul(400n,365n),u),
    correction_room: N.le(146097n,u), era_room: N.le(Nat.mul(26n,400n),u), limit: N.lt(Nat.mul(32n,u),cap)}

def fit(+u: Nat,+cap: Nat,+x: Nat,+k: Nat,upper: N.le(x,Nat.mul(k,u)),count: N.le(k,32n),limit: N.lt(Nat.mul(32n,u),cap)) -> N.lt(x,cap):
  N.lt_of_le_of_lt(x,Nat.mul(32n,u),cap,N.le_trans(x,Nat.mul(k,u),Nat.mul(32n,u),upper,N.mul_le_mul_right(k,32n,u,count)),limit)

def fit.one(+u: Nat,+cap: Nat,+x: Nat,h: N.le(x,u),lim: N.lt(Nat.mul(32n,u),cap)) -> N.lt(x,cap):
  fit(u,cap,x,1n,(%N.one_mul_sym(u) : N.le(x,_); h),{==},lim)

def add.bound(+u: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,ha: N.le(x,Nat.mul(a,u)),hb: N.le(y,Nat.mul(b,u))) -> N.le(Nat.add(x,y),Nat.mul(Nat.add(a,b),u)):
  %N.add_mul_sym(a,b,u) : N.le(Nat.add(x,y),_)
  N.add_le_add(x,y,Nat.mul(a,u),Nat.mul(b,u),ha,hb)

def one(+u: Nat,+x: Nat,h: N.le(x,u)) -> N.le(x,Nat.mul(1n,u)):
  %N.one_mul_sym(u) : N.le(x,_)
  h

def small(+u: Nat,+x: Nat,h: N.le(x,2000n),lim: N.le(2000n,u)) -> N.le(x,u):
  N.le_trans(x,2000n,u,h,lim)

def yr.nonnegative(+y: Nat) -> N.le(Nat.div(y,100n),Nat.add(Nat.mul(y,365n),Nat.div(y,4n))):
  +m = Nat.mul(y,365n)
  +t = Nat.add(m,Nat.div(y,4n))
  +le : N.le(y,m) = (%N.mul_one(y) : N.le(_,m); N.mul_le_mul_left(1n,365n,y,{==}))
  N.le_trans(Nat.div(y,100n),y,t,N.div_le_self(y,100n),N.le_trans(y,m,t,le,N.le_add_right(m,Nat.div(y,4n))))

def year.mul(+y: Nat,+u: Nat,h: N.le(y,400n),bound: N.le(Nat.mul(400n,365n),u)) -> N.le(Nat.mul(y,365n),u):
  N.le_trans(Nat.mul(y,365n),Nat.mul(400n,365n),u,N.mul_le_mul_right(y,400n,365n,h),bound)

def year.mul.flip(+y: Nat,+u: Nat,h: N.le(y,400n),bound: N.le(Nat.mul(400n,365n),u)) -> N.le(Nat.mul(365n,y),u):
  %Equal.sym(Nat,Nat.mul(365n,y),Nat.mul(y,365n),N.mul_comm(365n,y)) : N.le(_,u)
  year.mul(y,u,h,bound)

def year.part(+y: Nat,+b: Nat,+u: Nat,h: N.le(y,400n),limit: N.le(2000n,u)) -> N.le(Nat.div(y,b),u):
  N.le_trans(Nat.div(y,b),y,u,N.div_le_self(y,b),small(u,y,N.le_trans(y,400n,2000n,h,{==}),limit))

def era.part(+e: Nat,+b: Nat,+u: Nat,h: N.le(e,25n),limit: N.le(b,u)) -> N.le(Nat.mul(e,b),Nat.mul(25n,u)):
  N.mul_le_mul(e,b,25n,u,h,limit)

def era.years(+e: Nat,+u: Nat,h: N.le(e,25n),limit: N.le(Nat.mul(26n,400n),u)) -> N.le(Nat.mul(e,400n),u):
  N.le_trans(Nat.mul(e,400n),Nat.mul(26n,400n),u,N.mul_le_mul_right(e,26n,400n,N.le_trans(e,25n,26n,h,{==})),limit)

def encoder(+base: Nat,+e: Nat,+y: Nat,+doy: Nat,+u: Nat,+cap: Nat,sz: Size<base,u,cap>,
  he: N.le(e,25n),+hy: N.le(y,400n),hd: N.le(doy,365n)) -> Enc.Fits<base,e,y,doy,cap>:
  Size{base_room,+small_room,yr_room,_,_,+lim} = sz
  +h = Nat.mul(e,base)
  +n = Nat.mul(y,365n)
  +q = Nat.div(y,4n)
  +r = Nat.div(y,100n)
  +eh = era.part(e,base,u,he,base_room)
  +en = year.mul(y,u,hy,yr_room)
  +et = add.bound(u,25n,1n,h,n,eh,one(u,n,en))
  +es = add.bound(u,26n,1n,Nat.add(h,n),q,et,one(u,q,year.part(y,4n,u,hy,small_room)))
  +pre = Enc.before.century(h,y)
  +sub = Nat.sub(pre,r)
  +sh = N.le_trans(sub,pre,Nat.mul(27n,u),N.sub_le(pre,r),es)
  +ed = one(u,doy,small(u,doy,N.le_trans(doy,365n,2000n,hd,{==}),small_room))
  +finish = add.bound(u,27n,1n,sub,doy,sh,ed)
  Enc.Fits{fit(u,cap,h,25n,eh,{==},lim),fit.one(u,cap,n,en,lim),fit(u,cap,Nat.add(h,n),26n,et,{==},lim),fit(u,cap,pre,27n,es,{==},lim),
    yr.nonnegative(y),fit(u,cap,Nat.add(sub,doy),28n,finish,{==},lim)}

def multiple.bound(+v: Nat,+r: Nat,e: {Nat.mul(v,4n) == r : Nat}) -> N.le(v,r):
  %e : N.le(v,_)
  %N.mul_one(v) : N.le(_,Nat.mul(v,4n))
  N.mul_le_mul_left(1n,4n,v,{==})

def correction.under(+z: Nat,e: {Nat.mul(36524n,4n) == 146096n : Nat}) -> N.le(Nat.div(z,146096n),YW.correction1(z)):
  +a = Nat.div(z,146096n)
  +b = Nat.div(z,36524n)
  +x = YW.correction0(z)
  +no = Q.lower.mul(146095n,z,a,N.le_refl(a))
  +le = N.mul_le_mul_left(36524n,146096n,a,multiple.bound(36524n,146096n,e))
  N.le_trans(a,b,Nat.add(x,b),Q.lower(36523n,z,a,N.le_trans(Nat.mul(a,36524n),Nat.mul(a,146096n),z,le,no)),N.le_add_left(b,x))

def correction.fit(+z: Nat,+u: Nat,+cap: Nat,+lim: N.lt(Nat.mul(32n,u),cap),+h: N.le(z,u)) -> N.lt(YW.correction1(z),cap):
  +d = Nat.div(z,1460n)
  +q = Nat.div(z,36524n)
  +x = YW.correction0(z)
  +low = N.le_trans(x,z,u,N.sub_le(z,d),h)
  +hi = N.le_trans(q,z,u,N.div_le_self(z,36524n),h)
  fit(u,cap,YW.correction1(z),2n,add.bound(u,1n,1n,x,q,one(u,x,low),one(u,q,hi)),{==},lim)

def limit_from(+x: Nat,+top: Nat,+lit: Nat,h: N.le(x,top),e: {top == lit : Nat}) -> N.le(x,lit):
  %e : N.le(x,_)
  h

def small_product(+a: Nat,+b: Nat,+out: Nat,h: {Nat.mul(b,a) == out : Nat}) -> {Nat.mul(a,b) == out : Nat}:
  Equal.trans(Nat,Nat.mul(a,b),Nat.mul(b,a),out,N.mul_comm(a,b),h)

def product_parts(+a: Nat,+b: Nat,+c: Nat,+n: Nat,+x: Nat,+y: Nat,+out: Nat,e: {Nat.add(a,b) == n : Nat},
  ea: {Nat.mul(a,c) == x : Nat},eb: {Nat.mul(b,c) == y : Nat},s: {Nat.add(x,y) == out : Nat}) ->
  {Nat.mul(n,c) == out : Nat}:
  %e : {Nat.mul(_,c) == out : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(a,b),c),Nat.add(Nat.mul(a,c),Nat.mul(b,c)),N.add_mul(a,b,c)) : {_ == out : Nat}
  %Equal.sym(Nat,Nat.mul(a,c),x,ea) : {Nat.add(_,Nat.mul(b,c)) == out : Nat}
  %Equal.sym(Nat,Nat.mul(b,c),y,eb) : {Nat.add(x,_) == out : Nat}
  s

def month_product() -> {Nat.mul(153n,11n) == 1683n : Nat}:
  small_product(153n,11n,1683n,product_parts(5n,6n,153n,11n,765n,918n,1683n,{==},{==},{==},{==}))

def day_product() -> {Nat.mul(5n,365n) == 1825n : Nat}:
  product_parts(2n,3n,365n,5n,730n,1095n,1825n,{==},{==},product_parts(1n,2n,365n,3n,365n,730n,1095n,{==},{==},{==},{==}),{==})

def add_limit(+x: Nat,+k: Nat,+top: Nat,+limit: Nat,eq: {Nat.add(k,top) == limit : Nat},h: N.le(x,top)) -> N.le(Nat.add(x,k),limit):
  %eq : N.le(Nat.add(x,k),_)
  %N.add_comm(k,x) : N.le(_,Nat.add(k,top))
  N.add_le_add_left(x,top,k,h)

def small.month(+m: Nat,+doy: Nat,+u: Nat,+cap: Nat,+lim: N.lt(Nat.mul(32n,u),cap),+tiny: N.le(2000n,u),
  hm: N.lt(m,12n),hd: N.le(doy,365n)) ->
  +Sigma<N.lt(Nat.mul(153n,m),cap),_ => +Sigma<N.lt(Nat.add(Nat.mul(153n,m),2n),cap),_ =>
    +Sigma<N.lt(Nat.mul(5n,doy),cap),_ => N.lt(Nat.add(Nat.mul(5n,doy),2n),cap)>>>:
  +m0 = Nat.mul(153n,m)
  +d0 = Nat.mul(5n,doy)
  +mf = limit_from(m0,Nat.mul(153n,11n),1683n,N.mul_le_mul_left(m,11n,153n,N.le_of_lt_succ(m,11n,hm)),month_product())
  +df = limit_from(d0,Nat.mul(5n,365n),1825n,N.mul_le_mul_left(doy,365n,5n,hd),day_product())
  (fit.one(u,cap,m0,small(u,m0,N.le_trans(m0,1683n,2000n,mf,{==}),tiny),lim),
    (fit.one(u,cap,Nat.add(m0,2n),small(u,Nat.add(m0,2n),N.le_trans(Nat.add(m0,2n),1685n,2000n,add_limit(m0,2n,1683n,1685n,{==},mf),{==}),tiny),lim),
      (fit.one(u,cap,d0,small(u,d0,N.le_trans(d0,1825n,2000n,df,{==}),tiny),lim),
       fit.one(u,cap,Nat.add(d0,2n),small(u,Nat.add(d0,2n),N.le_trans(Nat.add(d0,2n),1827n,2000n,add_limit(d0,2n,1825n,1827n,{==},df),{==}),tiny),lim))))

def decoder(+base: Nat,+e: Nat,+z: Nat,+y: Nat,+m: Nat,+doy: Nat,+u: Nat,+cap: Nat,sz: Size<base,u,cap>,
  +he: N.le(e,25n),+hy: N.le(y,400n),hz: N.lt(z,146097n),
  +century: {Nat.mul(36524n,4n) == 146096n : Nat},
  month: +Sigma<N.lt(Nat.mul(153n,m),cap),_ => +Sigma<N.lt(Nat.add(Nat.mul(153n,m),2n),cap),_ =>
    +Sigma<N.lt(Nat.mul(5n,doy),cap),_ => N.lt(Nat.add(Nat.mul(5n,doy),2n),cap)>>>) -> Dec.Bounds<base,e,z,y,m,doy,cap>:
  Size{br,+tiny,yr,cr,er,+lim} = sz
  (mf,rest) = month
  (ma,more) = rest
  (df,da) = more
  +b = Nat.mul(365n,y)
  +q = Nat.div(y,4n)
  +yb = year.mul.flip(y,u,hy,yr)
  +qb = year.part(y,4n,u,hy,tiny)
  +eb = era.years(e,u,he,er)
  +corr = correction.fit(z,u,cap,lim,N.le_trans(z,146097n,u,N.le_of_lt(z,146097n,hz),cr))
  Dec.Bounds{fit(u,cap,Nat.mul(e,base),25n,era.part(e,base,u,he,br),{==},lim),corr,correction.under(z,century),
    fit.one(u,cap,b,yb,lim),fit(u,cap,Nat.add(b,q),2n,add.bound(u,1n,1n,b,q,one(u,b,yb),one(u,q,qb)),{==},lim),
    (%N.mul_comm(y,365n) : N.le(Nat.div(y,100n),Nat.add(_,q)); yr.nonnegative(y)),df,da,mf,ma,
    fit.one(u,cap,Nat.mul(e,400n),eb,lim),fit(u,cap,Nat.add(y,Nat.mul(e,400n)),2n,
      add.bound(u,1n,1n,y,Nat.mul(e,400n),one(u,y,small(u,y,N.le_trans(y,400n,2000n,hy,{==}),tiny)),one(u,Nat.mul(e,400n),eb)),{==},lim)}
