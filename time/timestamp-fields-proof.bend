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

def fields(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+n: U32,date: D.Valid<y,m,d>,
  +clock: {rest(h,mi,s,n) == True{} : Bool}) -> Valid<y,m,d,h,mi,s,n>:
  D.Valid{hy,+lo,+hi,_,dl,du} = date
  +b = Bool.and(mm(s),ns(n))
  +c = Bool.and(mm(mi),b)
  +tail = V.and.right(hh(h),c,clock)
  +ss = V.and.right(mm(mi),b,tail)
  Valid{smaller(y,10000,9999n,10000n,{==},hy,N.lt_succ_self(9999n)),smaller(m,100,12n,100n,{==},hi,{==}),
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
