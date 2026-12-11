import Base
import ./pure.bend as T
import ./civil-date-proof.bend as D
import ./civil-valid-proof.bend as V
import ./civil-month-proof.bend as M
import ./civil-word-proof.bend as W
import ./civil-epoch-proof.bend as Epoch
import ./timestamp-decimal-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./civil-constant-proof.bend as C

# The parser reads one month number from a twelve-entry table, indexed from zero.
def month_back(+m: U32) -> {U32.add(U32.sub(m,1),1) == m : U32}:
  match m:
    case U32{+w}:
      +one : Word(32n) = WCon{True{},Word.zero(31n)}
      Equal.cong(Word(32n),U32,v => U32{v},Word.add(32n,Word.sub(32n,w,one),one),w,
        Epoch.restore.plus(32n,w,one,True{}))

def month_index(+m: U32,+n: Nat,e: {U32.to_nat(m) == n : Nat},+lo: N.le(1n,n),hi: N.le(n,12n)) -> N.lt(U32.to_nat(U32.sub(m,1)),12n):
  %Equal.sym(Nat,U32.to_nat(U32.sub(m,1)),Nat.sub(n,1n),W.sub(m,1,n,1n,e,{==},lo)) : N.lt(_,12n)
  D.day_bound(n,12n,lo,hi)

def weekday_index(+d: T.Date) -> N.lt(U32.to_nat(U32.sub(T.Date.weekday(d),1)),7n):
  +n = U32.add(T.Date.to_z(d),2)
  +m = U32.mod(n,7)
  %Equal.sym(U32,U32.sub(T.Date.weekday(d),1),m,A.add_sub(m,1)) : N.lt(U32.to_nat(_),7n)
  %Equal.sym(Nat,U32.to_nat(m),Nat.mod(U32.to_nat(n),7n),L.u32_mod_nat(n,7,{==})) : N.lt(_,7n)
  N.mod_lt(U32.to_nat(n),6n)

def days_limit(m: Nat,leap: Bool) -> N.le(M.width(m,leap),31n):
  match m:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n:
      match leap:
        case True{}: {==}
        case False{}: {==}
    case 12n+p: {==}

def day_upper(+d: U32,+m: Nat,+l: Bool,low: N.le(1n,U32.to_nat(d)),h: N.lt(D.model.day(d),M.width(m,l))) -> N.le(U32.to_nat(d),31n):
  +n = U32.to_nat(d)
  +k = D.model.day(d)
  +su = Equal.trans(Nat,1n+k,Nat.add(k,1n),n,N.add_comm(1n,k),N.sub_add_cancel(n,1n,low))
  %su : N.le(_,31n)
  N.le_trans(1n+k,M.width(m,l),31n,N.succ_le_of_lt(k,M.width(m,l),h),days_limit(m,l))

def smaller(+x: U32,+b: U32,+v: Nat,+limit: Nat,eq: {U32.to_nat(b) == limit : Nat},hx: N.le(U32.to_nat(x),v),hb: N.lt(v,limit)) ->
  {U32.is_lt(x,b) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(x,b),Nat.is_lt(U32.to_nat(x),U32.to_nat(b)),L.u32_is_lt_nat(x,b)) : {_ == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(b),limit,eq) : N.lt(U32.to_nat(x),_)
  N.lt_of_le_of_lt(U32.to_nat(x),v,limit,hx,hb)

def clock_small(+x: U32,+b: U32,+m: Nat,e: {U32.to_nat(b) == m : Nat},h: {U32.is_le(x,b) == True{} : Bool},hi: N.lt(m,100n)) ->
  {U32.is_lt(x,100) == True{} : Bool}:
  smaller(x,100,m,100n,{==},(%W.le(x,b,U32.to_nat(x),m,{==},e) : {_ == True{} : Bool}; h),hi)

def hh(+h: U32) -> Bool: U32.is_le(h,23)
def mm(+m: U32) -> Bool: U32.is_le(m,59)
def ns(+n: U32) -> Bool: U32.is_lt(n,1000000000)
def rest(+h: U32,+mi: U32,+s: U32,+n: U32) -> Bool:
  Bool.and(hh(h),Bool.and(mm(mi),Bool.and(mm(s),ns(n))))

type Valid<-y: U32,-m: U32,-d: U32,-h: U32,-mi: U32,-s: U32,-n: U32> is Data:
  Valid{year: {U32.is_lt(y,10000) == True{} : Bool}, month: {U32.is_lt(m,100) == True{} : Bool},
    day: {U32.is_lt(d,100) == True{} : Bool}, hour: {U32.is_lt(h,100) == True{} : Bool},
    min: {U32.is_lt(mi,100) == True{} : Bool}, sec: {U32.is_lt(s,100) == True{} : Bool},
    nanos: {ns(n) == True{} : Bool}, month_index: N.lt(U32.to_nat(U32.sub(m,1)),12n)}

def double.n625() -> {Nat.double(625n) == 1250n : Nat}:
  C.stretch(113n,226n,512n,1024n,625n,1250n,{==},{==},{==},{==})

def double.n738() -> {Nat.double(738n) == 1476n : Nat}:
  C.stretch(226n,452n,512n,1024n,738n,1476n,{==},{==},{==},{==})

def double.n904() -> {Nat.double(904n) == 1808n : Nat}:
  C.stretch(392n,784n,512n,1024n,904n,1808n,{==},{==},{==},{==})

def double.n964() -> {Nat.double(964n) == 1928n : Nat}:
  C.stretch(452n,904n,512n,1024n,964n,1928n,{==},{==},{==},{==})

def double.n1250() -> {Nat.double(1250n) == 2500n : Nat}:
  C.stretch(738n,1476n,512n,1024n,1250n,2500n,double.n738(),{==},{==},{==})

def double.n1416() -> {Nat.double(1416n) == 2832n : Nat}:
  C.stretch(904n,1808n,512n,1024n,1416n,2832n,double.n904(),{==},{==},{==})

def double.n1476() -> {Nat.double(1476n) == 2952n : Nat}:
  C.stretch(964n,1928n,512n,1024n,1476n,2952n,double.n964(),{==},{==},{==})

def double.n1928() -> {Nat.double(1928n) == 3856n : Nat}:
  C.stretch(1416n,2832n,512n,1024n,1928n,3856n,double.n1416(),{==},{==},{==})

def double.n1988() -> {Nat.double(1988n) == 3976n : Nat}:
  C.stretch(1476n,2952n,512n,1024n,1988n,3976n,double.n1476(),{==},{==},{==})

def double.n2440() -> {Nat.double(2440n) == 4880n : Nat}:
  C.stretch(1928n,3856n,512n,1024n,2440n,4880n,double.n1928(),{==},{==},{==})

def double.n2500() -> {Nat.double(2500n) == 5000n : Nat}:
  C.stretch(1988n,3976n,512n,1024n,2500n,5000n,double.n1988(),{==},{==},{==})

def double.n2952() -> {Nat.double(2952n) == 5904n : Nat}:
  C.stretch(2440n,4880n,512n,1024n,2952n,5904n,double.n2440(),{==},{==},{==})

def double.n3464() -> {Nat.double(3464n) == 6928n : Nat}:
  C.stretch(2952n,5904n,512n,1024n,3464n,6928n,double.n2952(),{==},{==},{==})

def double.n3976() -> {Nat.double(3976n) == 7952n : Nat}:
  C.stretch(3464n,6928n,512n,1024n,3976n,7952n,double.n3464(),{==},{==},{==})

def double.n4488() -> {Nat.double(4488n) == 8976n : Nat}:
  C.stretch(3976n,7952n,512n,1024n,4488n,8976n,double.n3976(),{==},{==},{==})

def double.n5000() -> {Nat.double(5000n) == 10000n : Nat}:
  C.stretch(4488n,8976n,512n,1024n,5000n,10000n,double.n4488(),{==},{==},{==})

def year_limit() -> {U32.to_nat(10000) == 10000n : Nat}:
  +w18 = Word.zero(18n)
  +e18 = L.word_zero_nat(18n)
  +w19 : Word(19n) = WCon{True{},w18}
  +e19 = C.odd(18n,w18,0n,0n,e18,{==})
  +w20 : Word(20n) = WCon{False{},w19}
  +e20 = C.even(19n,w19,1n,2n,e19,{==})
  +w21 : Word(21n) = WCon{False{},w20}
  +e21 = C.even(20n,w20,2n,4n,e20,{==})
  +w22 : Word(22n) = WCon{True{},w21}
  +e22 = C.odd(21n,w21,4n,8n,e21,{==})
  +w23 : Word(23n) = WCon{True{},w22}
  +e23 = C.odd(22n,w22,9n,18n,e22,{==})
  +w24 : Word(24n) = WCon{True{},w23}
  +e24 = C.odd(23n,w23,19n,38n,e23,{==})
  +w25 : Word(25n) = WCon{False{},w24}
  +e25 = C.even(24n,w24,39n,78n,e24,{==})
  +w26 : Word(26n) = WCon{False{},w25}
  +e26 = C.even(25n,w25,78n,156n,e25,{==})
  +w27 : Word(27n) = WCon{False{},w26}
  +e27 = C.even(26n,w26,156n,312n,e26,{==})
  +w28 : Word(28n) = WCon{True{},w27}
  +e28 = C.odd(27n,w27,312n,624n,e27,{==})
  +w29 : Word(29n) = WCon{False{},w28}
  +e29 = C.even(28n,w28,625n,1250n,e28,double.n625())
  +w30 : Word(30n) = WCon{False{},w29}
  +e30 = C.even(29n,w29,1250n,2500n,e29,double.n1250())
  +w31 : Word(31n) = WCon{False{},w30}
  +e31 = C.even(30n,w30,2500n,5000n,e30,double.n2500())
  +w32 : Word(32n) = WCon{False{},w31}
  +e32 = C.even(31n,w31,5000n,10000n,e31,double.n5000())
  C.value(10000,w32,10000n,{==},e32)


def fields(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+n: U32,date: D.Valid<y,m,d>,
  +clock: {rest(h,mi,s,n) == True{} : Bool}) -> Valid<y,m,d,h,mi,s,n>:
  D.Valid{hy,+lo,+hi,_,dl,du} = date
  +b = Bool.and(mm(s),ns(n))
  +c = Bool.and(mm(mi),b)
  +tail = V.and.right(hh(h),c,clock)
  +ss = V.and.right(mm(mi),b,tail)
  Valid{smaller(y,10000,9999n,10000n,year_limit(),hy,N.lt_succ_self(9999n)),smaller(m,100,12n,100n,{==},hi,{==}),
    smaller(d,100,31n,100n,{==},day_upper(d,V.model(U32.to_nat(m)),T.Date.is_leap(y),dl,du),{==}),
    clock_small(h,23,23n,{==},V.and.left(hh(h),c,clock),{==}),
    clock_small(mi,59,59n,{==},V.and.left(mm(mi),b,tail),{==}),
    clock_small(s,59,59n,{==},V.and.left(mm(s),ns(n),ss),{==}),
    V.and.right(mm(s),ns(n),ss),month_index(m,U32.to_nat(m),{==},lo,hi)}

def valid(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+n: U32,
  +v: {T.DateTime.valid(T.DateTime{T.Date{y,m,d},h,mi,s,n}) == True{} : Bool}) -> Valid<y,m,d,h,mi,s,n>:
  +a = T.Date.valid(T.Date{y,m,d})
  +b = rest(h,mi,s,n)
  fields(y,m,d,h,mi,s,n,D.valid(y,m,d,V.and.left(a,b,v)),V.and.right(a,b,v))
