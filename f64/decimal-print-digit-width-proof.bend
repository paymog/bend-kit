import Base
import ./decimal-print-interval-proof.bend as End
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-retained-proof.bend as Order
import bend-mathlib@0.8.0.0/nat.bend as N

def strict(lt: Bool,+a: Nat,+b: Nat,test: {Cmp.is_lt(Nat.cmp(a,b)) == lt : Bool},guard: {Bool.not(lt) == False{} : Bool}) -> N.lt(a,b):
  match lt:
    case True{}: test
    case False{}: Equal.trans(Bool,Cmp.is_lt(Nat.cmp(a,b)),False{},True{},test,Equal.sym(Bool,True{},False{},guard))

def not_ge(+a: Nat,+b: Nat,h: {Cmp.is_ge(Nat.cmp(a,b)) == False{} : Bool}) -> N.lt(a,b):
  strict(Cmp.is_lt(Nat.cmp(a,b)),a,b,{==},(%Offset.not_ge(Nat.cmp(a,b)) : {_ == False{} : Bool}; h))

def limit(even: Bool,+r: Nat,+mp: Nat,+s: Nat,+d: Nat,
    guard: {End.above(even,Nat.add(r,mp),s) == False{} : Bool},inside: {End.below(even,Nat.mul(d,s),Nat.add(Nat.mul(r,10n),Nat.mul(mp,10n))) == True{} : Bool}) -> N.lt(d,10n):
  match even:
    case True{}:
      +u = Nat.add(r,mp)
      +p = Nat.mul(d,s)
      +v = Nat.add(Nat.mul(r,10n),Nat.mul(mp,10n))
      +end = Nat.mul(10n,s)
      +margin : N.lt(v,end) = (%N.add_mul(r,mp,10n) : N.lt(_,end); %N.mul_comm(s,10n) : N.lt(Nat.mul(u,10n),_); Order.scale_strict(u,s,10n,{==},not_ge(u,s,guard)))
      N.lt_of_mul_lt_mul_right(d,10n,s,N.lt_of_le_of_lt(p,v,end,inside,margin))
    case False{}:
      +u = Nat.add(r,mp)
      +p = Nat.mul(d,s)
      +v = Nat.add(Nat.mul(r,10n),Nat.mul(mp,10n))
      +end = Nat.mul(10n,s)
      +margin : N.le(v,end) = (%N.add_mul(r,mp,10n) : N.le(_,end); %N.mul_comm(s,10n) : N.le(Nat.mul(u,10n),_);
        N.mul_le_mul_right(u,s,10n,End.not_greater(Nat.cmp(u,s),guard)))
      N.lt_of_mul_lt_mul_right(d,10n,s,N.lt_of_lt_of_le(p,v,end,inside,margin))
