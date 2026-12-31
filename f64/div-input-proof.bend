import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def subtract_rank(+n: U32,+cut: U32,+a: Nat,+b: Nat,+ne: {U32.to_nat(n) == a : Nat},+ce: {U32.to_nat(cut) == b : Nat},+le: N.le(b,a)) ->
    {U32.to_nat(U32.sub(n,cut)) == Nat.sub(a,b) : Nat}:
  %ne : {U32.to_nat(U32.sub(n,cut)) == Nat.sub(_,b) : Nat}
  %ce : {U32.to_nat(U32.sub(n,cut)) == Nat.sub(U32.to_nat(n),_) : Nat}
  L.u32_sub_nat(n,cut,(%Equal.sym(Nat,U32.to_nat(n),a,ne) : N.le(U32.to_nat(cut),_);
    %Equal.sym(Nat,U32.to_nat(cut),b,ce) : N.le(_,a); le))

