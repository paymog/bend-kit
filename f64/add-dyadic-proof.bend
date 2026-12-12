import Base
import ./add-aligned-proof.bend as A
import ./add-aligned-residue-proof.bend as R
import ./decimal-fast-rational-proof.bend as Order
import ./decimal-estimate-room-proof.bend as P
import ./decimal-printer-offset-proof.bend as Offset
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def combine(same: Bool,+x: Nat,+y: Nat) -> Nat:
  match same:
    case True{}: Nat.add(x,y)
    case False{}: Nat.sub(x,y)

def scaled_sum(same: Bool,+a: Nat,+b: Nat,+p: Nat,+proper: N.le(b,a)) ->
    {Nat.mul(combine(same,a,b),p) == combine(same,Nat.mul(a,p),Nat.mul(b,p)) : Nat}:
  match same:
    case True{}: N.add_mul(a,b,p)
    case False{}:
      +t = Nat.sub(a,b)
      +m = Nat.mul(a,p)
      +n = Nat.mul(b,p)
      +r = Nat.mul(t,p)
      +split = Equal.trans(Nat,Nat.add(n,r),Nat.mul(Nat.add(b,t),p),m,
        Equal.sym(Nat,Nat.mul(Nat.add(b,t),p),Nat.add(n,r),N.add_mul(b,t,p)),
        Equal.cong(Nat,Nat,k => Nat.mul(k,p),Nat.add(b,t),a,Equal.trans(Nat,Nat.add(b,t),Nat.add(t,b),a,N.add_comm(b,t),N.sub_add_cancel(a,b,proper))))
      R.difference(m,n,r,N.mul_le_mul_right(b,a,p,proper),split)

def exponent_fit(+a: Nat,+big: Nat,+small: Nat,+gap: Nat,eq: {Nat.add(gap,small) == big : Nat}) ->
    {Nat.mul(Nat.mul(a,L.pow2(gap)),L.pow2(small)) == Nat.mul(a,L.pow2(big)) : Nat}:
  +g = L.pow2(gap)
  +p = L.pow2(small)
  +x = Nat.mul(a,Nat.mul(g,p))
  Equal.trans(Nat,Nat.mul(Nat.mul(a,g),p),x,Nat.mul(a,L.pow2(big)),N.mul_assoc(a,g,p),
    Equal.cong(Nat,Nat,k => Nat.mul(a,k),Nat.mul(g,p),L.pow2(big),P.split_power(gap,small,big,eq)))

def ordered(+a: Nat,+b: Nat,+big: Nat,+small: Nat,+gap: Nat,eq: {Nat.add(gap,small) == big : Nat},
    magnitudes: N.le(Nat.mul(b,L.pow2(small)),Nat.mul(a,L.pow2(big)))) -> N.le(b,Nat.mul(a,L.pow2(gap))):
  +p = L.pow2(small)
  +x = Nat.mul(a,L.pow2(gap))
  +y = Nat.mul(b,p)
  +e = exponent_fit(a,big,small,gap,eq)
  Order.reduce_le(Nat.is_le(b,x),b,x,p,{==},Field.pow2_pos(small),
    (%Equal.sym(Nat,Nat.mul(x,p),Nat.mul(a,L.pow2(big)),e) : N.le(y,_); magnitudes))


def retarget(same: Bool,+a: Nat,+b: Nat,+d: Nat,+p: Nat,+h: Nat,
    proper: N.le(b,Nat.mul(a,d)),eq: {Nat.mul(Nat.mul(a,d),p) == h : Nat}) ->
    {Nat.mul(A.target(same,a,b,d),p) == combine(same,h,Nat.mul(b,p)) : Nat}:
  match same:
    case True{}:
      %eq : {Nat.mul(A.target(True{},a,b,d),p) == combine(True{},_,Nat.mul(b,p)) : Nat}
      scaled_sum(True{},Nat.mul(a,d),b,p,proper)
    case False{}:
      %eq : {Nat.mul(A.target(False{},a,b,d),p) == combine(False{},_,Nat.mul(b,p)) : Nat}
      scaled_sum(False{},Nat.mul(a,d),b,p,proper)
def exact(+same: Bool,+a: Nat,+b: Nat,+big: U32,+small: U32,
    +le: N.le(U32.to_nat(small),U32.to_nat(big)),magnitudes: N.le(Nat.mul(b,L.pow2(U32.to_nat(small))),Nat.mul(a,L.pow2(U32.to_nat(big))))) ->
    {Nat.mul(A.target(same,a,b,L.pow2(U32.to_nat(U32.sub(big,small)))),L.pow2(U32.to_nat(small))) ==
      combine(same,Nat.mul(a,L.pow2(U32.to_nat(big))),Nat.mul(b,L.pow2(U32.to_nat(small)))) : Nat}:
  +x = U32.to_nat(big)
  +y = U32.to_nat(small)
  +k = U32.to_nat(U32.sub(big,small))
  +p = L.pow2(y)
  +h = Nat.mul(a,L.pow2(k))
  +n = Nat.mul(b,p)
  +basis = Offset.difference(big,small,le)
  +proper = ordered(a,b,x,y,k,basis,magnitudes)
  +balance = exponent_fit(a,x,y,k,basis)
  retarget(same,a,b,L.pow2(k),p,Nat.mul(a,L.pow2(x)),proper,balance)

