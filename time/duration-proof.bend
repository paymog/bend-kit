import Base
import ./pure.bend as T
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/u32.bend as W

def nanos(d: T.Duration) -> U32:
  T.Duration{s,n} = d
  n

def below(+r: Nat,d: T.Duration) -> Data:
  N.lt(U32.to_nat(nanos(d)),r)

def lt.upper(+x: Nat,+a: Nat,+b: Nat,e: {a == b : Nat},h: N.lt(x,a)) -> N.lt(x,b):
  %e : N.lt(x,_)
  h

def lt.lower(+x: Nat,+a: Nat,+b: Nat,e: {x == a : Nat},h: N.lt(x,b)) -> N.lt(a,b):
  %e : N.lt(_,b)
  h

def le.lower(+x: Nat,+a: Nat,+b: Nat,e: {x == a : Nat},h: N.le(x,b)) -> N.le(a,b):
  %e : N.le(_,b)
  h

def twice(+x: Nat) -> Nat: Nat.add(x,x)

def sum_bound(+x: Nat,+y: Nat,+r: Nat,hx: N.lt(x,r),hy: N.lt(y,r)) -> N.lt(Nat.add(x,y),twice(r)):
  N.lt_trans(Nat.add(x,y),Nat.add(r,y),twice(r),N.add_lt_add_right(x,r,y,hx),N.add_lt_add_left(y,r,r,hy))

def ge(+x: U32,+y: U32) -> {U32.is_ge(x,y) == Nat.is_le(U32.to_nat(y),U32.to_nat(x)) : Bool}:
  Equal.trans(Bool,U32.is_ge(x,y),Nat.is_ge(U32.to_nat(x),U32.to_nat(y)),Nat.is_le(U32.to_nat(y),U32.to_nat(x)),
    W.u32_is_ge_to_nat(x,y),N.is_ge_eq_is_le(U32.to_nat(x),U32.to_nat(y)))

def subtract_bound(+n: Nat,+r: Nat,+h: N.le(r,n),small: N.lt(n,twice(r))) -> N.lt(Nat.sub(n,r),r):
  N.lt_of_add_lt_add_left(r,Nat.sub(n,r),r,lt.lower(n,Nat.add(r,Nat.sub(n,r)),twice(r),
    Equal.sym(Nat,Nat.add(r,Nat.sub(n,r)),n,N.add_sub_of_le(r,n,h)),small))

def carry.nanos(c: Bool,+base: U32,+n: U32) -> U32:
  match c:
    case False{}: n
    case True{}: U32.sub(n,base)

def carry.runtime(c: Bool,s: I.I64,+n: U32) ->
  {nanos(T.Duration.carry(c,s,n)) == carry.nanos(c,1000000000,n) : U32}:
  match c:
    case False{}: {==}
    case True{}: {==}

def carry(c: Bool,+base: U32,+n: U32,+r: Nat,+e: {U32.to_nat(base) == r : Nat},
  h: N.lt(U32.to_nat(n),twice(r)),test: {U32.is_ge(n,base) == c : Bool}) -> N.lt(U32.to_nat(carry.nanos(c,base,n)),r):
  match c:
    case False{}:
      +b = U32.to_nat(base)
      +x = U32.to_nat(n)
      +no = Equal.trans(Bool,Nat.is_le(b,x),U32.is_ge(n,base),False{},
        Equal.sym(Bool,U32.is_ge(n,base),Nat.is_le(b,x),ge(n,base)),test)
      lt.upper(x,b,r,e,N.lt_of_not_le(b,x,no))
    case True{}:
      +b = U32.to_nat(base)
      +x = U32.to_nat(n)
      +le = Equal.trans(Bool,Nat.is_le(b,x),U32.is_ge(n,base),True{},
        Equal.sym(Bool,U32.is_ge(n,base),Nat.is_le(b,x),ge(n,base)),test)
      +lo = le.lower(b,r,x,e,le)
      +v = U32.to_nat(U32.sub(n,base))
      +sub = Equal.trans(Nat,v,Nat.sub(x,b),Nat.sub(x,r),
        L.u32_sub_nat(n,base,le),Equal.cong(Nat,Nat,k => Nat.sub(x,k),b,r,e))
      lt.lower(Nat.sub(x,r),v,r,Equal.sym(Nat,v,Nat.sub(x,r),sub),subtract_bound(x,r,lo,h))

def sum.exact(+r: Nat,+cap: Nat,+a: U32,+b: U32,eb: {cap == L.pow2(32n) : Nat},
  hm: N.le(twice(r),cap),h: N.lt(Nat.add(U32.to_nat(a),U32.to_nat(b)),twice(r))) ->
  {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  +n = Nat.add(U32.to_nat(a),U32.to_nat(b))
  L.u32_add_nat(a,b,lt.upper(n,cap,L.pow2(32n),eb,N.lt_of_lt_of_le(n,twice(r),cap,h,hm)))

def add(+r: Nat,+cap: Nat,e: {U32.to_nat(1000000000) == r : Nat},eb: {cap == L.pow2(32n) : Nat},
  hm: N.le(twice(r),cap),+a: T.Duration,+b: T.Duration,ha: below(r,a),hb: below(r,b)) ->
  below(r,T.Duration.add(a,b)):
  match a b:
    case T.Duration{sa,+na} T.Duration{sb,+nb}:
      +n = U32.add(na,nb)
      +bound = sum_bound(U32.to_nat(na),U32.to_nat(nb),r,ha,hb)
      +eq = sum.exact(r,cap,na,nb,eb,hm,bound)
      +lim = lt.lower(Nat.add(U32.to_nat(na),U32.to_nat(nb)),U32.to_nat(n),twice(r),
        Equal.sym(Nat,U32.to_nat(n),Nat.add(U32.to_nat(na),U32.to_nat(nb)),eq),bound)
      +c = U32.is_ge(n,1000000000)
      +s = I.I64.add(sa,sb)
      +out = nanos(T.Duration.carry(c,s,n))
      +model = carry.nanos(c,1000000000,n)
      +align = Equal.cong(U32,Nat,U32.to_nat,out,model,carry.runtime(c,s,n))
      lt.lower(U32.to_nat(model),U32.to_nat(out),r,Equal.sym(Nat,U32.to_nat(out),U32.to_nat(model),align),
        carry(c,1000000000,n,r,e,lim,{==}))
