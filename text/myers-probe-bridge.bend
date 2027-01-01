import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
def word_lt(+a: U32,+b: U32,+x: Nat,+y: Nat,ea: {U32.to_nat(a) == x : Nat},eb: {U32.to_nat(b) == y : Nat}) ->
  {U32.is_lt(a,b) == Nat.is_lt(x,y) : Bool}:
  %Equal.sym(Bool,U32.is_lt(a,b),Nat.is_lt(U32.to_nat(a),U32.to_nat(b)),L.u32_is_lt_nat(a,b)) : {_ == Nat.is_lt(x,y) : Bool}
  %Equal.sym(Nat,U32.to_nat(a),x,ea) : {Nat.is_lt(_,U32.to_nat(b)) == Nat.is_lt(x,y) : Bool}
  %Equal.sym(Nat,U32.to_nat(b),y,eb) : {Nat.is_lt(x,_) == Nat.is_lt(x,y) : Bool}
  {==}
