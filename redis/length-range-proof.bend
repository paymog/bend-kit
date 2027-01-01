import Base
import ./pure.bend as R
import ./decoder-entry-proof.bend as E
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bits/field-proof.bend as Field
import ../lemmas/perfect.bend as Perfect
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def nat_as(+a: U32,+b: U32,+n: Nat,ab: {a == b : U32},exact: {U32.to_nat(b) == n : Nat}) ->
    {U32.to_nat(a) == n : Nat}:
  %Equal.sym(U32,a,b,ab) : {U32.to_nat(_) == n : Nat}
  exact

def half() -> {U32.to_nat(2147483648) == L.pow2(31n) : Nat}:
  nat_as(2147483648,U32.shln(1,31n),L.pow2(31n),{==},Field.shln_one_nat(31n,{==}))

def grow_room(+x: Nat,+k: Nat,+cap: Nat, below: N.lt(x,k), at_least: N.le(2n,k),dbl: {Nat.add(k,k) == cap : Nat}) ->
    N.lt(Nat.add(x,2n),cap):
  +edge : N.le(Nat.add(k,2n),cap) = (
    %dbl : N.le(Nat.add(k,2n),_)
    N.add_le_add_left(2n,k,k,at_least))
  N.lt_of_lt_of_le(Nat.add(x,2n),Nat.add(k,2n),cap,N.add_lt_add_right(x,k,2n,below),edge)

def word_lt(+n: U32,+limit: U32,+p: Nat,exact: {U32.to_nat(limit) == p : Nat},
    h: {U32.is_lt(n,limit) == True{} : Bool}) -> N.lt(U32.to_nat(n),p):
  %exact : N.lt(U32.to_nat(n),_)
  %L.u32_is_lt_nat(n,limit) : {_ == True{} : Bool}
  h

def double_power(+k: Nat) -> {Nat.double(L.pow2(k)) == L.pow2(1n+k) : Nat}:
  {==}

def grow_power(+x: Nat,+d: Nat,below: N.lt(x,L.pow2(d)),enough: N.le(2n,L.pow2(d))) ->
    N.lt(Nat.add(x,2n),L.pow2(1n+d)):
  +p = L.pow2(d)
  +twice = Equal.trans(Nat,Nat.add(p,p),Nat.double(p),L.pow2(1n+d),
    Equal.sym(Nat,Nat.double(p),Nat.add(p,p),Perfect.double_eq_add(p)),double_power(d))
  grow_room(x,p,L.pow2(1n+d),below,enough,twice)

def short(+n: U32,h: {U32.is_lt(n,2147483648) == True{} : Bool}) -> N.lt(Nat.add(U32.to_nat(n),2n),L.pow2(32n)):
  +p = L.pow2(31n)
  +x = U32.to_nat(n)
  +below = word_lt(n,2147483648,p,half(),h)
  +two : {L.pow2(1n) == 2n : Nat} = {==}
  +enough : N.le(2n,p) = (%two : N.le(_,p); Packed.pow2_le(1n,31n,{==}))
  grow_power(x,31n,below,enough)

def impossible_word(+n: U32,bad: {U32.is_eq(n,n) == False{} : Bool}) -> Empty:
  +p = U32.to_nat(n)
  +self = Equal.trans(Bool,U32.is_eq(n,n),Nat.is_eq(p,p),True{},L.u32_is_eq_nat(n,n),N.is_eq_refl(p))
  E.impossible(Equal.trans(Bool,False{},U32.is_eq(n,n),True{},Equal.sym(Bool,U32.is_eq(n,n),False{},bad),self))

def select(good: Bool,nil: Bool,+lo: U32,+nil_code: U32,+bad_code: U32,+cap: Nat,
    valid: {good == True{} : Bool} -> N.lt(Nat.add(U32.to_nat(lo),2n),cap),
    not_nil: {U32.is_eq(Bool.pick(U32,good,lo,Bool.pick(U32,nil,nil_code,bad_code)),nil_code) == False{} : Bool},
    not_bad: {U32.is_eq(Bool.pick(U32,good,lo,Bool.pick(U32,nil,nil_code,bad_code)),bad_code) == False{} : Bool}) ->
    N.lt(Nat.add(U32.to_nat(Bool.pick(U32,good,lo,Bool.pick(U32,nil,nil_code,bad_code))),2n),cap):
  match good nil:
    case True{} _: valid({==})
    case False{} True{}: Empty.absurd(N.lt(Nat.add(U32.to_nat(nil_code),2n),cap),impossible_word(nil_code,not_nil))
    case False{} False{}: Empty.absurd(N.lt(Nat.add(U32.to_nat(bad_code),2n),cap),impossible_word(bad_code,not_bad))

def live(num: R.Num,not_nil: {U32.is_eq(R.len.of(num),4294967295) == False{} : Bool},
    not_bad: {U32.is_eq(R.len.of(num),4294967294) == False{} : Bool}) ->
    N.lt(Nat.add(U32.to_nat(R.len.of(num)),2n),L.pow2(32n)):
  R.Num{+neg,+hi,+lo,+ok} = num
  +u = U32.is_lt(lo,2147483648)
  +z = U32.is_eq(hi,0)
  +nonneg = Bool.not(neg)
  +nil = Bool.and(ok,Bool.and(neg,Bool.and(z,U32.is_eq(lo,1))))
  +good = Bool.and(ok,Bool.and(nonneg,Bool.and(z,u)))
  +value = Bool.pick(U32,good,lo,Bool.pick(U32,nil,4294967295,4294967294))
  +exact : {value == R.len.of(R.Num{neg,hi,lo,ok}) : U32} = {==}
  %exact : N.lt(Nat.add(U32.to_nat(_),2n),L.pow2(32n))
  select(good,nil,lo,4294967295,4294967294,L.pow2(32n),
    h => short(lo,Model.and_right(z,u,Model.and_right(nonneg,Bool.and(z,u),Model.and_right(ok,Bool.and(nonneg,Bool.and(z,u)),h)))),
    (%Equal.sym(U32,value,R.len.of(R.Num{neg,hi,lo,ok}),exact) : {U32.is_eq(_,4294967295) == False{} : Bool}; not_nil),
    (%Equal.sym(U32,value,R.len.of(R.Num{neg,hi,lo,ok}),exact) : {U32.is_eq(_,4294967294) == False{} : Bool}; not_bad))
