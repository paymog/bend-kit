import Base
import ./add-aligned-residue-proof.bend as R
import ./add-dyadic-proof.bend as D
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-grid-proof.bend as Grid
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scale_ledger(+q: Nat,+r: Nat,+k: Nat,+big: Nat,+small: Nat,+target: Nat,+C: Nat,+bias: Nat,
    exp: {Nat.add(k,small) == big : Nat},finish: {R.source(q,L.pow2(k),r) == target : Nat},physical: {Nat.mul(target,L.pow2(small)) == C : Nat}) ->
    {Nat.mul(Nat.mul(R.source(q,L.pow2(k),r),L.pow2(big)),L.pow2(bias)) == Nat.mul(C,Nat.mul(L.pow2(k),L.pow2(bias))) : Nat}:
  +d = L.pow2(k)
  +p = L.pow2(small)
  +b = L.pow2(bias)
  +x = R.source(q,d,r)
  +goal = Nat.mul(C,Nat.mul(d,b))
  +raw = Nat.mul(Nat.mul(target,L.pow2(big)),b)
  +open = Nat.mul(Nat.mul(Nat.mul(target,d),p),b)
  +swap = Nat.mul(Nat.mul(Nat.mul(target,p),d),b)
  +out = Nat.mul(Nat.mul(C,d),b)
  Equal.trans(Nat,Nat.mul(Nat.mul(x,L.pow2(big)),b),raw,goal,
    Equal.cong(Nat,Nat,t => Nat.mul(Nat.mul(t,L.pow2(big)),b),x,target,finish),
    Equal.trans(Nat,raw,open,goal,Equal.cong(Nat,Nat,t => Nat.mul(t,b),Nat.mul(target,L.pow2(big)),Nat.mul(Nat.mul(target,d),p),
      Equal.sym(Nat,Nat.mul(Nat.mul(target,d),p),Nat.mul(target,L.pow2(big)),D.exponent_fit(target,big,small,k,exp))),
      Equal.trans(Nat,open,swap,goal,Equal.cong(Nat,Nat,t => Nat.mul(t,b),Nat.mul(Nat.mul(target,d),p),Nat.mul(Nat.mul(target,p),d),Big.product_order(target,d,p)),
        Equal.trans(Nat,swap,out,goal,Equal.cong(Nat,Nat,t => Nat.mul(Nat.mul(t,d),b),Nat.mul(target,p),C,physical),N.mul_assoc(C,d,b)))))

def positive(+q: Nat,+r: Nat,+d: Nat,+e: Nat,+target: Nat,+C: Nat,live: N.lt(0n,q),pos: N.lt(0n,d),
    finish: {R.source(q,d,r) == target : Nat},physical: {Nat.mul(target,L.pow2(e)) == C : Nat}) -> N.lt(0n,C):
  +a = Nat.mul(q,d)
  +lo = Grid.mul_pos(q,d,live,pos)
  +fit : N.lt(0n,target) = (%finish : N.lt(0n,_); N.lt_of_lt_of_le(0n,a,R.source(q,d,r),lo,N.le_add_right(a,r)))
  %physical : N.lt(0n,_)
  Grid.mul_pos(target,L.pow2(e),fit,Field.pow2_pos(e))
