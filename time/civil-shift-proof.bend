import Base
import ./pure.bend as T
import ./civil-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word.back(+w: U32,+old: U32,+by: U32,+delta: Nat,e: {U32.to_nat(w) == Nat.add(U32.to_nat(old),delta) : Nat},
  h: {U32.to_nat(by) == delta : Nat}) -> {U32.sub(w,by) == old : U32}:
  +x = U32.to_nat(old)
  +s = Nat.add(x,delta)
  +out = U32.to_nat(U32.sub(w,by))
  L.u32_to_nat_inj(U32.sub(w,by),old,Equal.trans(Nat,out,Nat.sub(s,delta),x,W.sub(w,by,s,delta,e,h,N.le_add_left(delta,x)),N.add_sub_cancel(x,delta)))

def word.forward(+w: U32,+old: U32,+by: U32,+delta: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},
  +e: {U32.to_nat(old) == Nat.add(U32.to_nat(w),delta) : Nat},h: {U32.to_nat(by) == delta : Nat},fit: N.lt(U32.to_nat(old),cap)) ->
  {U32.add(w,by) == old : U32}:
  +x = U32.to_nat(w)
  +s = Nat.add(x,delta)
  +b : N.lt(s,cap) = (%e : N.lt(_,cap); fit)
  L.u32_to_nat_inj(U32.add(w,by),old,Equal.trans(Nat,U32.to_nat(U32.add(w,by)),s,U32.to_nat(old),
    W.add(w,by,x,delta,cap,ec,{==},h,b),Equal.sym(Nat,U32.to_nat(old),s,e)))

def fin.mar(+y: U32,+m: U32,+d: U32,+shifted_year: U32,+mp: U32,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},
  ey: {U32.to_nat(shifted_year) == Nat.add(U32.to_nat(y),400n) : Nat},em: {U32.to_nat(m) == Nat.add(U32.to_nat(mp),3n) : Nat},
  mf: N.lt(U32.to_nat(m),cap)) ->
  {T.Date.of_z.fin(True{},shifted_year,mp,d) == T.Date{y,m,d} : T.Date}:
  +a = U32.sub(shifted_year,400)
  +b = U32.add(mp,3)
  +ee = word.back(shifted_year,y,400,400n,ey,{==})
  +ff = word.forward(mp,m,3,3n,cap,ec,em,{==},mf)
  Equal.trans(T.Date,T.Date{a,b,d},T.Date{y,b,d},T.Date{y,m,d},
    Equal.cong(U32,T.Date,v => T.Date{v,b,d},a,y,ee),Equal.cong(U32,T.Date,v => T.Date{y,v,d},b,m,ff))

def fin.jf(+y: U32,+m: U32,+d: U32,+shifted_year: U32,+mp: U32,
  ey: {U32.to_nat(shifted_year) == Nat.add(U32.to_nat(y),399n) : Nat},em: {U32.to_nat(mp) == Nat.add(U32.to_nat(m),9n) : Nat}) ->
  {T.Date.of_z.fin(False{},shifted_year,mp,d) == T.Date{y,m,d} : T.Date}:
  +a = U32.sub(shifted_year,399)
  +b = U32.sub(mp,9)
  +ee = word.back(shifted_year,y,399,399n,ey,{==})
  +ff = word.back(mp,m,9,9n,em,{==})
  Equal.trans(T.Date,T.Date{a,b,d},T.Date{y,b,d},T.Date{y,m,d},
    Equal.cong(U32,T.Date,v => T.Date{v,b,d},a,y,ee),Equal.cong(U32,T.Date,v => T.Date{y,v,d},b,m,ff))
