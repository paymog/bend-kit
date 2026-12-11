import Base
import ./civil-date-proof.bend as D
import ./civil-normalize-proof.bend as S
import ./civil-year-proof.bend as Y
import ./civil-quotient-proof.bend as Q
import ./civil-cycle-proof.bend as C
import ./civil-month-proof.bend as M
import ./civil-layout-proof.bend as P
import ./duration-carry-proof.bend as A
import ./civil-valid-proof.bend as V
import bend-mathlib@0.8.0.0/nat.bend as N

def first(+year: Nat) -> Nat: Nat.add(year,Q.start(10n))
def last(+year: Nat) -> Nat: Nat.add(year,305n)

def month.mono(+a: Nat,+b: Nat,h: N.le(a,b)) -> N.le(Q.start(a),Q.start(b)):
  +x = Nat.mul(a,153n)
  +y = Nat.mul(b,153n)
  N.div_le_div(Nat.add(x,2n),Nat.add(y,2n),4n,N.add_le_add_right(x,y,2n,N.mul_le_mul_right(a,b,153n,h)))

def base.lower(+b: Nat,+e: Nat,+r: Nat,+min: Nat,h: N.le(min,b),he: N.le(1n,e)) -> N.le(min,A.pack(b,e,r)):
  +p = Nat.mul(b,e)
  +order : N.le(b,p) = (%N.mul_one(b) : N.le(_,p); N.mul_le_mul_left(1n,e,b,he))
  N.le_trans(min,b,A.pack(b,e,r),h,N.le_trans(b,p,A.pack(b,e,r),order,N.le_add_left(p,r)))

def no.march(+y: Nat,+m: Nat,shift: {D.mshift(m) == 400n : Nat},h: N.lt(D.shifted(y,m),400n)) -> Empty:
  +x = Nat.add(y,400n)
  +e = Equal.cong(Nat,Nat,v => Nat.add(y,v),D.mshift(m),400n,shift)
  +h1 : N.lt(x,400n) = (%e : N.lt(_,400n); h)
  N.lt_irrefl(400n)(N.lt_of_le_of_lt(400n,x,400n,N.le_add_left(400n,y),h1))

def janfeb.year(+y: Nat,+m: Nat,e: {D.mshift(m) == 399n : Nat},h: N.lt(D.shifted(y,m),400n)) -> {D.era.year(y,m) == 399n : Nat}:
  +x = Nat.add(y,399n)
  +ey = Equal.cong(Nat,Nat,v => Nat.add(y,v),D.mshift(m),399n,e)
  +h1 : N.lt(x,400n) = (%ey : N.lt(_,400n); h)
  +le = N.le_of_lt_succ(x,399n,h1)
  +y0 = N.le_zero_eq(y,(%N.add_le_add_iff_right_sym(y,0n,399n) : {_ == True{} : Bool}; le))
  +s = Equal.trans(Nat,D.shifted(y,m),x,399n,ey,Equal.cong(Nat,Nat,v => Nat.add(v,399n),y,0n,y0))
  Equal.trans(Nat,D.era.year(y,m),Nat.mod(399n,400n),399n,Equal.cong(Nat,Nat,v => Nat.mod(v,400n),D.shifted(y,m),399n,s),{==})

def transport.lower(+base: Nat,+target: Nat,+lo: Nat,+hi: Nat,e: {base == target : Nat},order: N.le(lo,hi)) ->
  N.le(Nat.add(target,lo),Nat.add(base,hi)):
  %e : N.le(Nat.add(_,lo),Nat.add(base,hi))
  N.add_le_add_left(lo,hi,base,order)

def first.doe(+y: Nat,+m: Nat,+d: Nat,+year: Nat,year_eq: {Y.start(399n) == year : Nat},
  +lo: N.le(1n,m),h: N.lt(D.shifted(y,m),400n),shape: S.Month<Nat.is_le(m,2n),m>) -> N.le(first(year),D.doe(y,m,d)):
  match shape:
    case S.MarchOn{_,e,_,_}: Empty.absurd(N.le(first(year),D.doe(y,m,d)),no.march(y,m,e,h))
    case S.JanFeb{_,ys,mp,_}:
      +r = D.era.year(y,m)
      +n = V.model(m)
      +e = janfeb.year(y,m,ys,h)
      +p : N.le(10n,n) = (%Equal.sym(Nat,n,Nat.add(m,9n),mp) : N.le(10n,_); N.add_le_add_right(1n,m,9n,lo))
      +q = month.mono(10n,n,p)
      +date = D.doy(m,d)
      +z = N.le_trans(Q.start(10n),Q.start(n),date,q,N.le_add_right(Q.start(n),Nat.sub(d,1n)))
      transport.lower(Y.start(r),year,Q.start(10n),date,
        Equal.trans(Nat,Y.start(r),Y.start(399n),year,Equal.cong(Nat,Nat,v => Y.start(v),r,399n,e),year_eq),z)

def min.within(+y: Nat,+m: Nat,+d: Nat,+e: Nat,+r: Nat,+b: Nat,+year: Nat,year_eq: {Y.start(399n) == year : Nat},
  h: {D.era(y,m) == e : Nat},er: {D.doe(y,m,d) == r : Nat},
  lo: N.le(1n,m),mshape: S.Month<Nat.is_le(m,2n),m>,bound: N.le(first(year),b)) -> N.le(first(year),A.pack(b,e,r)):
  match e:
    case 1n+k: base.lower(b,1n+k,r,first(year),bound,N.succ_le_succ(0n,k,N.zero_le(k)))
    case 0n:
      +x = D.shifted(y,m)
      +v = Nat.div(x,400n)
      +lt : N.lt(v,1n) = (%Equal.sym(Nat,v,0n,h) : N.lt(_,1n); {==})
      +real = Q.upper.mul(399n,x,1n,lt)
      +lower : N.le(first(year),r) = (%er : N.le(first(year),_); first.doe(y,m,d,year,year_eq,lo,real,mshape))
      %N.mul_zero_sym(b) : N.le(first(year),Nat.add(r,_))
      %N.add_zero_sym(r) : N.le(first(year),_)
      lower

def lower.era.max(+b: Nat,+e: Nat,+r: Nat,+year: Nat,he: N.lt(e,25n),hr: N.lt(r,b)) -> N.le(A.pack(b,e,r),A.pack(b,25n,last(year))):
  +lo = A.pack(b,e,r)
  +hi = Nat.mul(b,25n)
  N.le_trans(lo,hi,A.pack(b,25n,last(year)),N.le_of_lt(lo,hi,C.pack.below(b,e,r,25n,hr,he)),N.le_add_left(hi,last(year)))

def start.parts(+y: Nat,+j: Nat,+k: Nat,e: {Nat.div(y,4n) == j : Nat},f: {Nat.div(y,100n) == k : Nat}) ->
  {Y.start(y) == Nat.sub(Nat.add(Nat.mul(y,365n),j),k) : Nat}:
  %e : {Y.start(y) == Nat.sub(Nat.add(Nat.mul(y,365n),_),k) : Nat}
  %f : {Y.start(y) == Nat.sub(Nat.add(Nat.mul(y,365n),Nat.div(y,4n)),_) : Nat}
  {==}

def end_margin(+e: Nat,+year: Nat,ey: {Nat.sub(e,3n) == year : Nat},h: N.le(3n,e)) -> N.le(e,last(year)):
  %ey : N.le(e,Nat.add(_,305n))
  %N.sub_add_cancel(e,3n,h) : N.le(_,Nat.add(Nat.sub(e,3n),305n))
  N.add_le_add_left(3n,305n,Nat.sub(e,3n),{==})

def younger(+yr: Nat,+doy: Nat,+year: Nat,year_eq: {Y.start(399n) == year : Nat},+h: N.lt(yr,399n),f: N.le(doy,365n)) ->
  N.le(Nat.add(Y.start(yr),doy),last(year)):
  +x = Nat.mul(yr,365n)
  +q = Nat.div(yr,4n)
  +a = Nat.mul(398n,365n)
  +b = Nat.mul(399n,365n)
  +e = Nat.add(b,99n)
  +r = Nat.add(Nat.add(a,99n),365n)
  +m = Nat.add(Nat.add(x,q),doy)
  +o = Nat.add(Y.start(yr),doy)
  +hb = N.le_of_lt_succ(q,99n,Q.upper(3n,yr,100n,N.lt_trans(yr,399n,400n,h,{==})))
  +h0 = N.add_le_add_right(Y.start(yr),Nat.add(x,q),doy,N.sub_le(Nat.add(x,q),Nat.div(yr,100n)))
  +h1 = N.add_le_add(Nat.add(x,q),doy,Nat.add(a,99n),365n,N.add_le_add(x,q,a,99n,N.mul_le_mul_right(yr,398n,365n,N.le_of_lt_succ(yr,398n,h)),hb),f)
  +e0 = Equal.trans(Nat,r,Nat.add(Nat.add(a,365n),99n),e,A.swap_tail(a,99n,365n),
    Y.add.left(99n,Nat.add(a,365n),b,N.succ_mul_sym(398n,365n)))
  +start = start.parts(399n,99n,3n,{==},{==})
  +h2 = end_margin(e,year,Equal.trans(Nat,Nat.sub(e,3n),Y.start(399n),year,
    Equal.sym(Nat,Y.start(399n),Nat.sub(e,3n),start),year_eq),N.le_trans(3n,99n,e,{==},N.le_add_left(99n,b)))
  N.le_trans(o,m,last(year),h0,N.le_trans(m,r,last(year),h1,(%Equal.sym(Nat,r,e,e0) : N.le(_,last(year)); h2)))

def final.shift(+y: Nat,+m: Nat,era: {D.era(y,m) == 25n : Nat},year: {D.era.year(y,m) == 399n : Nat},
  top: {A.pack(400n,25n,399n) == 10399n : Nat}) -> {D.shifted(y,m) == 10399n : Nat}:
  +s = D.shifted(y,m)
  +e : {s == A.pack(400n,25n,399n) : Nat} = (%era : {s == A.pack(400n,_,399n) : Nat};
    %year : {s == A.pack(400n,D.era(y,m),_) : Nat}; P.unpack(s,399n))
  Equal.trans(Nat,s,A.pack(400n,25n,399n),10399n,e,top)

def final.march(+y: Nat,+m: Nat,hy: N.le(y,9999n),e: {D.shifted(y,m) == 10399n : Nat},shape: S.Month<Nat.is_le(m,2n),m>) -> N.lt(V.model(m),10n):
  match shape:
    case S.MarchOn{_,_,_,early}: early
    case S.JanFeb{_,shift,_,_}:
      +pre = Nat.add(y,399n)
      +x = Nat.add(9999n,399n)
      +h = N.add_le_add_right(y,9999n,399n,hy)
      +eq = Equal.cong(Nat,Nat,v => Nat.add(y,v),D.mshift(m),399n,shift)
      +r = Equal.trans(Nat,pre,D.shifted(y,m),10399n,Equal.sym(Nat,D.shifted(y,m),pre,eq),e)
      +q : N.le(10399n,10398n) = (%r : N.le(_,10398n);
        %Equal.sym(Nat,x,10398n,Equal.trans(Nat,x,Nat.add(399n,9999n),10398n,N.add_comm(9999n,399n),{==})) : N.le(pre,_); h)
      Empty.absurd(N.lt(V.model(m),10n),V.impossible(q))

def final.offset(+m: Nat,+d: Nat,+leap: Bool,+h: N.lt(V.model(m),10n),hd: N.lt(Nat.sub(d,1n),M.width(V.model(m),leap))) -> N.le(D.doy(m,d),305n):
  +p = V.model(m)
  +r = D.doy(m,d)
  +b = Q.start(1n+p)
  +lo = N.succ_le_of_lt(p,10n,h)
  +bound = M.between(p,Nat.sub(d,1n),M.width(p,leap),hd,M.month.limit(p,leap,N.lt_trans(p,10n,12n,h,{==})))
  N.le_of_lt_succ(r,305n,N.lt_of_lt_of_le(r,b,306n,bound,month.mono(1n+p,10n,lo)))

def latest(young: Bool,+y: Nat,+m: Nat,+d: Nat,+leap: Bool,+upper: Nat,upper_eq: {Y.start(399n) == upper : Nat},
  e: {Nat.is_lt(D.era.year(y,m),399n) == young : Bool},
  era: {D.era(y,m) == 25n : Nat},year: N.lt(D.era.year(y,m),400n),hy: N.le(y,9999n),
  h: N.le(D.doy(m,d),365n),hd: N.lt(Nat.sub(d,1n),M.width(V.model(m),leap)),
  shape: S.Month<Nat.is_le(m,2n),m>,top: {A.pack(400n,25n,399n) == 10399n : Nat}) -> N.le(D.doe(y,m,d),last(upper)):
  match young:
    case True{}: younger(D.era.year(y,m),D.doy(m,d),upper,upper_eq,e,h)
    case False{}:
      +yr = D.era.year(y,m)
      +dy = D.doy(m,d)
      +ey = N.le_antisymm(yr,399n,N.le_of_lt_succ(yr,399n,year),N.le_of_not_lt(yr,399n,e))
      +h0 = final.march(y,m,hy,final.shift(y,m,era,ey,top),shape)
      +eq = Equal.trans(Nat,Y.start(yr),Y.start(399n),upper,Equal.cong(Nat,Nat,v => Y.start(v),yr,399n,ey),upper_eq)
      %Equal.sym(Nat,Y.start(yr),upper,eq) : N.le(Nat.add(_,dy),last(upper))
      N.add_le_add_left(dy,305n,upper,final.offset(m,d,leap,h0,hd))

def max.within(early: Bool,+b: Nat,+y: Nat,+m: Nat,+d: Nat,+leap: Bool,+upper: Nat,upper_eq: {Y.start(399n) == upper : Nat},
  e: {Nat.is_lt(D.era(y,m),25n) == early : Bool},
  he: N.le(D.era(y,m),25n),z: N.lt(D.doe(y,m,d),b),hy: N.le(y,9999n),h: N.le(D.doy(m,d),365n),
  hd: N.lt(Nat.sub(d,1n),M.width(V.model(m),leap)),shape: S.Month<Nat.is_le(m,2n),m>,top: {A.pack(400n,25n,399n) == 10399n : Nat}) ->
  N.le(A.pack(b,D.era(y,m),D.doe(y,m,d)),A.pack(b,25n,last(upper))):
  match early:
    case True{}: lower.era.max(b,D.era(y,m),D.doe(y,m,d),upper,e,z)
    case False{}:
      +er = D.era(y,m)
      +dd = D.doe(y,m,d)
      +ee = N.le_antisymm(er,25n,he,N.le_of_not_lt(er,25n,e))
      +p = latest(Nat.is_lt(D.era.year(y,m),399n),y,m,d,leap,upper,upper_eq,{==},ee,D.bounds.year(y,m),hy,h,hd,shape,top)
      %Equal.sym(Nat,er,25n,ee) : N.le(A.pack(b,_,dd),A.pack(b,25n,last(upper)))
      N.add_le_add_right(dd,last(upper),Nat.mul(b,25n),p)
