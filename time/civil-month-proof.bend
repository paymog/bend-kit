import Base
import ./civil-quotient-proof.bend as Q
import bend-mathlib@0.8.0.0/nat.bend as N

def feb(leap: Bool) -> Nat:
  match leap:
    case False{}: 28n
    case True{}: 29n

def width(m: Nat,leap: Bool) -> Nat:
  match m:
    case 1n: 30n
    case 3n: 30n
    case 6n: 30n
    case 8n: 30n
    case 11n: feb(leap)
    case _: 31n

def offset(+m: Nat,+d: Nat) -> Nat: Nat.add(Q.start(m),d)

def between(+m: Nat,+d: Nat,+len: Nat,h: N.lt(d,len),fit: N.le(Nat.add(Q.start(m),len),Q.start(1n+m))) ->
  N.lt(offset(m,d),Q.start(1n+m)):
  N.lt_of_lt_of_le(offset(m,d),Nat.add(Q.start(m),len),Q.start(1n+m),N.add_lt_add_left(d,len,Q.start(m),h),fit)

def feb.limit(leap: Bool) -> N.le(Nat.add(Q.start(11n),width(11n,leap)),Q.start(12n)):
  match leap:
    case False{}: {==}
    case True{}: {==}

def month.limit(m: Nat,+leap: Bool,small: N.lt(m,12n)) -> N.le(Nat.add(Q.start(m),width(m,leap)),Q.start(1n+m)):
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
    case 11n: feb.limit(leap)
    case 12n+ +r: Empty.absurd(N.le(Nat.add(Q.start(12n+r),width(12n+r,leap)),Q.start(1n+12n+r)),
      N.lt_irrefl(12n)(N.lt_of_le_of_lt(12n,12n+r,12n,N.le_add_right(12n,r),small)))

def recover(+m: Nat,+d: Nat,+leap: Bool,small: N.lt(m,12n),hd: N.lt(d,width(m,leap))) -> {Q.index(offset(m,d)) == m : Nat}:
  Q.month(m,offset(m,d),N.le_add_right(Q.start(m),d),between(m,d,width(m,leap),hd,month.limit(m,leap,small)))

def feb.day(leap: Bool) -> N.le(Nat.add(Q.start(11n),width(11n,leap)),366n):
  match leap:
    case False{}: {==}
    case True{}: {==}

def day.limit(m: Nat,+leap: Bool,small: N.lt(m,12n)) -> N.le(Nat.add(Q.start(m),width(m,leap)),366n):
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
    case 11n: feb.day(leap)
    case 12n+ +r: Empty.absurd(N.le(Nat.add(Q.start(12n+r),width(12n+r,leap)),366n),
      N.lt_irrefl(12n)(N.lt_of_le_of_lt(12n,12n+r,12n,N.le_add_right(12n,r),small)))

def total.bound(+m: Nat,+d: Nat,+leap: Bool,small: N.lt(m,12n),hd: N.lt(d,width(m,leap))) -> N.le(offset(m,d),365n):
  +z = offset(m,d)
  +end = Nat.add(Q.start(m),width(m,leap))
  N.le_of_lt_succ(z,365n,N.lt_of_lt_of_le(z,end,366n,N.add_lt_add_left(d,width(m,leap),Q.start(m),hd),day.limit(m,leap,small)))

def last.ordinary(+m: Nat,+leap: Bool,+d: Nat,hd: N.lt(d,width(m,leap)),e: {offset(m,d) == 365n : Nat},
  fit: N.le(Nat.add(Q.start(m),width(m,leap)),365n)) -> +Sigma<{m == 11n : Nat},_ => {leap == True{} : Bool}>:
  +v = offset(m,d)
  +h = N.lt_of_lt_of_le(v,Nat.add(Q.start(m),width(m,leap)),365n,N.add_lt_add_left(d,width(m,leap),Q.start(m),hd),fit)
  Empty.absurd(+Sigma<{m == 11n : Nat},_ => {leap == True{} : Bool}>,N.lt_irrefl(365n)(%e : N.lt(_,365n); h))

def exceptional.end(m: Nat,leap: Bool,+d: Nat,small: N.lt(m,12n),hd: N.lt(d,width(m,leap)),
  e: {offset(m,d) == 365n : Nat}) -> +Sigma<{m == 11n : Nat},_ => {leap == True{} : Bool}>:
  match m leap:
    case 11n True{}: ({==},{==})
    case 11n False{}: last.ordinary(11n,False{},d,hd,e,{==})
    case 0n f: last.ordinary(0n,f,d,hd,e,{==})
    case 1n f: last.ordinary(1n,f,d,hd,e,{==})
    case 2n f: last.ordinary(2n,f,d,hd,e,{==})
    case 3n f: last.ordinary(3n,f,d,hd,e,{==})
    case 4n f: last.ordinary(4n,f,d,hd,e,{==})
    case 5n f: last.ordinary(5n,f,d,hd,e,{==})
    case 6n f: last.ordinary(6n,f,d,hd,e,{==})
    case 7n f: last.ordinary(7n,f,d,hd,e,{==})
    case 8n f: last.ordinary(8n,f,d,hd,e,{==})
    case 9n f: last.ordinary(9n,f,d,hd,e,{==})
    case 10n f: last.ordinary(10n,f,d,hd,e,{==})
    case 12n+ +r f: Empty.absurd(+Sigma<{12n+r == 11n : Nat},_ => {f == True{} : Bool}>,
      N.lt_irrefl(12n)(N.lt_of_le_of_lt(12n,12n+r,12n,N.le_add_right(12n,r),small)))
