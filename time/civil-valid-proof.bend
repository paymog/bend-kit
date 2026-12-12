import Base
import ./pure.bend as T
import ./civil-word-proof.bend as W
import ./civil-month-proof.bend as M
import ./duration-proof.bend as D
import ./civil-year-limit-proof.bend as Limit
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def holds(p: Bool) -> Data:
  match p:
    case True{}: Unit
    case False{}: Empty

def impossible(v: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool,False{},True{},v) : holds(_)
  Unit{}

def and.left(p: Bool,+q: Bool,h: {Bool.and(p,q) == True{} : Bool}) -> {p == True{} : Bool}:
  match p:
    case False{}: Empty.absurd({False{} == True{} : Bool},impossible(h))
    case True{}: {==}

def and.right(p: Bool,+q: Bool,h: {Bool.and(p,q) == True{} : Bool}) -> {q == True{} : Bool}:
  match p:
    case False{}: Empty.absurd({q == True{} : Bool},impossible(h))
    case True{}: h

def ge(+n: U32,+d: U32) -> {U32.is_ge(n,d) == Nat.is_le(U32.to_nat(d),U32.to_nat(n)) : Bool}:
  D.ge(n,d)

def date.year(+y: U32,+m: U32,+d: U32,h: {T.Date.valid(T.Date{y,m,d}) == True{} : Bool}) -> N.le(U32.to_nat(y),9999n):
  +a = U32.is_ge(d,1)
  +b = U32.is_le(d,T.Date.days_in_month(y,m))
  +j = U32.is_le(y,9999)
  %W.le(y,9999,U32.to_nat(y),9999n,{==},Limit.upper_year()) : {_ == True{} : Bool}
  and.left(j,Bool.and(a,b),h)

def day.flags(+y: U32,+m: U32,+d: U32,h: {T.Date.valid(T.Date{y,m,d}) == True{} : Bool}) ->
  {Bool.and(U32.is_ge(d,1),U32.is_le(d,T.Date.days_in_month(y,m))) == True{} : Bool}:
  and.right(U32.is_le(y,9999),Bool.and(U32.is_ge(d,1),U32.is_le(d,T.Date.days_in_month(y,m))),h)

def day.lower(+y: U32,+m: U32,+d: U32,h: {T.Date.valid(T.Date{y,m,d}) == True{} : Bool}) -> N.le(1n,U32.to_nat(d)):
  %ge(d,1) : {_ == True{} : Bool}
  and.left(U32.is_ge(d,1),U32.is_le(d,T.Date.days_in_month(y,m)),day.flags(y,m,d,h))

def day.upper(+y: U32,+m: U32,+d: U32,h: {T.Date.valid(T.Date{y,m,d}) == True{} : Bool}) -> N.le(U32.to_nat(d),U32.to_nat(T.Date.days_in_month(y,m))):
  +v = T.Date.days_in_month(y,m)
  %L.u32_is_le_nat(d,v) : {_ == True{} : Bool}
  and.right(U32.is_ge(d,1),U32.is_le(d,v),day.flags(y,m,d,h))

def model(m: Nat) -> Nat:
  match m:
    case 1n: 10n
    case 2n: 11n
    case 3n+rest: rest
    case 0n: 0n

def good.width(+m: U32) -> Bool:
  Bool.and(U32.is_ge(m,1),U32.is_le(m,12))

def month.feb(+m: U32,e: {U32.is_eq(m,2) == True{} : Bool}) -> +Sigma<N.le(1n,U32.to_nat(m)),_ => N.le(U32.to_nat(m),12n)>:
  +n = U32.to_nat(m)
  +q = N.eq_of_is_eq(n,2n,(%L.u32_is_eq_nat(m,2) : {_ == True{} : Bool}; e))
  %Equal.sym(Nat,n,2n,q) : +Sigma<N.le(1n,_),_ => N.le(_,12n)>
  ({==},{==})

def month.inside(+m: U32,+e: {good.width(m) == True{} : Bool}) -> +Sigma<N.le(1n,U32.to_nat(m)),_ => N.le(U32.to_nat(m),12n)>:
  +a = U32.is_ge(m,1)
  +b = U32.is_le(m,12)
  ((%ge(m,1) : {_ == True{} : Bool}; and.left(a,b,e)),
    (%L.u32_is_le_nat(m,12) : {_ == True{} : Bool}; and.right(a,b,e)))

def month.zero(+y: U32,+m: U32,ef: {U32.is_eq(m,2) == False{} : Bool},eg: {good.width(m) == False{} : Bool}) ->
  {T.Date.days_in_month(y,m) == 0 : U32}:
  +rest = (30 + ((m + (m >> 3n)) .&. 1) : U32)
  %Equal.sym(Bool,U32.is_eq(m,2),False{},ef) :
    {Bool.pick(U32,_,Bool.pick(U32,T.Date.is_leap(y),29,28),Bool.pick(U32,good.width(m),rest,0)) == 0 : U32}
  %Equal.sym(Bool,good.width(m),False{},eg) : {Bool.pick(U32,_,rest,0) == 0 : U32}
  {==}

def month.invalid(+y: U32,+m: U32,+d: U32,ef: {U32.is_eq(m,2) == False{} : Bool},eg: {good.width(m) == False{} : Bool},
  lo: N.le(1n,U32.to_nat(d)),hi: N.le(U32.to_nat(d),U32.to_nat(T.Date.days_in_month(y,m)))) ->
  +Sigma<N.le(1n,U32.to_nat(m)),_ => N.le(U32.to_nat(m),12n)>:
  +n = U32.to_nat(d)
  +zero : N.le(n,0n) = (%month.zero(y,m,ef,eg) : N.le(n,U32.to_nat(_)); hi)
  Empty.absurd(+Sigma<N.le(1n,U32.to_nat(m)),_ => N.le(U32.to_nat(m),12n)>,impossible(N.le_trans(1n,n,0n,lo,zero)))
def month.check(feb: Bool,good: Bool,+y: U32,+m: U32,+d: U32,ef: {U32.is_eq(m,2) == feb : Bool},eg: {good.width(m) == good : Bool},
  lo: N.le(1n,U32.to_nat(d)),hi: N.le(U32.to_nat(d),U32.to_nat(T.Date.days_in_month(y,m)))) ->
  +Sigma<N.le(1n,U32.to_nat(m)),_ => N.le(U32.to_nat(m),12n)>:
  match feb good:
    case True{} _: month.feb(m,ef)
    case False{} True{}: month.inside(m,eg)
    case False{} False{}: month.invalid(y,m,d,ef,eg,lo,hi)

def month.window(+y: U32,+m: U32,+d: U32,+v: {T.Date.valid(T.Date{y,m,d}) == True{} : Bool}) ->
  +Sigma<N.le(1n,U32.to_nat(m)),_ => N.le(U32.to_nat(m),12n)>:
  +lim = day.upper(y,m,d,v)
  month.check(U32.is_eq(m,2),good.width(m),y,m,d,{==},{==},day.lower(y,m,d,v),lim)


def width.at(+y: U32,+m: U32,+target: U32,+n: Nat,e: {U32.to_nat(m) == n : Nat},f: {U32.to_nat(target) == n : Nat}) ->
  {U32.to_nat(T.Date.days_in_month(y,m)) == U32.to_nat(T.Date.days_in_month(y,target)) : Nat}:
  +eq = Equal.trans(Nat,U32.to_nat(m),n,U32.to_nat(target),e,Equal.sym(Nat,U32.to_nat(target),n,f))
  Equal.cong(U32,Nat,v => U32.to_nat(T.Date.days_in_month(y,v)),m,target,L.u32_to_nat_inj(m,target,eq))

def feb.width(leap: Bool) -> {U32.to_nat(Bool.pick(U32,leap,29,28)) == M.feb(leap) : Nat}:
  match leap:
    case True{}: {==}
    case False{}: {==}

def count(+y: U32,+m: U32,n: Nat,e: {U32.to_nat(m) == n : Nat},lo: N.le(1n,n),hi: N.le(n,12n)) ->
  {U32.to_nat(T.Date.days_in_month(y,m)) == M.width(model(n),T.Date.is_leap(y)) : Nat}:
  match n:
    case 0n: Empty.absurd({U32.to_nat(T.Date.days_in_month(y,m)) == M.width(model(0n),T.Date.is_leap(y)) : Nat},impossible(lo))
    case 1n: width.at(y,m,1,1n,e,{==})
    case 2n:
      Equal.trans(Nat,U32.to_nat(T.Date.days_in_month(y,m)),U32.to_nat(T.Date.days_in_month(y,2)),M.feb(T.Date.is_leap(y)),
        width.at(y,m,2,2n,e,{==}),feb.width(T.Date.is_leap(y)))
    case 3n: width.at(y,m,3,3n,e,{==})
    case 4n: width.at(y,m,4,4n,e,{==})
    case 5n: width.at(y,m,5,5n,e,{==})
    case 6n: width.at(y,m,6,6n,e,{==})
    case 7n: width.at(y,m,7,7n,e,{==})
    case 8n: width.at(y,m,8,8n,e,{==})
    case 9n: width.at(y,m,9,9n,e,{==})
    case 10n: width.at(y,m,10,10n,e,{==})
    case 11n: width.at(y,m,11,11n,e,{==})
    case 12n: width.at(y,m,12,12n,e,{==})
    case 13n+ +r:
      Empty.absurd({U32.to_nat(T.Date.days_in_month(y,m)) == M.width(model(13n+r),T.Date.is_leap(y)) : Nat},
        impossible(N.le_trans(13n,13n+r,12n,N.le_add_right(13n,r),hi)))

def model.fits(n: Nat,lo: N.le(1n,n),hi: N.le(n,12n)) -> N.lt(model(n),12n):
  match n:
    case 0n: Empty.absurd(N.lt(model(0n),12n),impossible(lo))
    case 1n: {==}
    case 2n: {==}
    case 3n+ +r:
      +base = N.le_of_succ_le_succ(2n+r,11n,hi)
      +mid = N.le_of_succ_le_succ(1n+r,10n,base)
      N.lt_of_le_of_lt(r,9n,12n,N.le_of_succ_le_succ(r,9n,mid),{==})
