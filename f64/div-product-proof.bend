import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-add-proof.bend as Add
import ./decimal-mul32-proof.bend as Mul
import ./decimal-limb-proof.bend as Big
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def combine(+b: Nat,+u: Nat,+v: Nat,+w: Nat,+carry: Nat,+l: Nat,low: {Nat.add(Nat.mul(carry,b),l) == Nat.mul(u,w) : Nat}) ->
    {Nat.add(Nat.mul(Nat.add(Nat.mul(u,v),carry),b),l) == Nat.mul(u,Nat.add(Nat.mul(v,b),w)) : Nat}:
  +p = Nat.mul(u,v)
  +q = Nat.mul(carry,b)
  +t = Nat.mul(p,b)
  %Equal.sym(Nat,Nat.mul(Nat.add(p,carry),b),Nat.add(t,q),N.add_mul(p,carry,b)) : {Nat.add(_,l) == Nat.mul(u,Nat.add(Nat.mul(v,b),w)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(t,q),l),Nat.add(t,Nat.add(q,l)),N.add_assoc(t,q,l)) : {_ == Nat.mul(u,Nat.add(Nat.mul(v,b),w)) : Nat}
  %Equal.sym(Nat,Nat.add(q,l),Nat.mul(u,w),low) : {Nat.add(t,_) == Nat.mul(u,Nat.add(Nat.mul(v,b),w)) : Nat}
  %Equal.sym(Nat,t,Nat.mul(u,Nat.mul(v,b)),N.mul_assoc(u,v,b)) : {Nat.add(_,Nat.mul(u,w)) == Nat.mul(u,Nat.add(Nat.mul(v,b),w)) : Nat}
  Equal.sym(Nat,Nat.mul(u,Nat.add(Nat.mul(v,b),w)),Nat.add(Nat.mul(u,Nat.mul(v,b)),Nat.mul(u,w)),N.mul_add(u,Nat.mul(v,b),w))

def upper(+b: Nat,+a: U32,+h: U32,+c: U32,+word: {L.pow2(32n) == b : Nat},
    +fit: N.lt(Nat.add(Nat.mul(U32.to_nat(a),U32.to_nat(h)),U32.to_nat(c)),b)) ->
    {U32.to_nat(U32.add(U32.mul(a,h),c)) == Nat.add(Nat.mul(U32.to_nat(a),U32.to_nat(h)),U32.to_nat(c)) : Nat}:
  +x = Nat.mul(U32.to_nat(a),U32.to_nat(h))
  +z = U32.to_nat(c)
  +p = U32.to_nat(U32.mul(a,h))
  +eq = L.u32_mul_nat(a,h,Big.below_word(x,b,word,N.lt_of_le_of_lt(x,Nat.add(x,z),b,N.le_add_right(x,z),fit)))
  +room : N.lt(Nat.add(p,z),b) = (%Equal.sym(Nat,p,x,eq) : N.lt(Nat.add(_,z),b); fit)
  Equal.trans(Nat,U32.to_nat(U32.add(U32.mul(a,h),c)),Nat.add(p,z),Nat.add(x,z),
    L.u32_add_nat(U32.mul(a,h),c,Big.below_word(Nat.add(p,z),b,word,room)),Equal.cong(Nat,Nat,k => Nat.add(k,z),p,x,eq))

def at(+b: Nat,+a: U32,+h: U32,+l: U32,low: F.W2,+word: {L.pow2(32n) == b : Nat},
    rank: {W.rank(b,low) == Nat.mul(U32.to_nat(a),U32.to_nat(l)) : Nat},
    fit: N.lt(Nat.mul(U32.to_nat(a),W.rank(b,F.W2{h,l})),Nat.mul(b,b))) ->
    {W.rank(b,F.div.product(U32.mul(a,h),low)) == Nat.mul(U32.to_nat(a),W.rank(b,F.W2{h,l})) : Nat}:
  match low:
    case F.W2{+c,+t}:
      +u = U32.to_nat(a)
      +v = U32.to_nat(h)
      +z = U32.to_nat(t)
      +s = Nat.add(Nat.mul(u,v),U32.to_nat(c))
      +m = Nat.mul(s,b)
      +r = Nat.mul(u,W.rank(b,F.W2{h,l}))
      +eq = combine(b,u,v,U32.to_nat(l),U32.to_nat(c),z,rank)
      +bound = N.lt_of_mul_lt_mul_right(s,b,b,N.lt_of_le_of_lt(m,r,Nat.mul(b,b),(%eq : N.le(m,_); N.le_add_right(m,z)),fit))
      %Equal.sym(Nat,U32.to_nat(U32.add(U32.mul(a,h),c)),s,upper(b,a,h,c,word,bound)) : {Nat.add(Nat.mul(_,b),z) == r : Nat}
      eq

def exact(+b: Nat,+r: Nat,+a: U32,d: F.W2,word: {L.pow2(32n) == b : Nat},radix: Add.Radix<r,b>,
    fit: N.lt(Nat.mul(U32.to_nat(a),W.rank(b,d)),Nat.mul(b,b))) ->
    {W.rank(b,F.div.times(a,d)) == Nat.mul(U32.to_nat(a),W.rank(b,d)) : Nat}:
  match d:
    case F.W2{+h,+l}: at(b,a,h,l,F.mul32(a,l),word,Mul.exact(r,b,a,l,radix),fit)
