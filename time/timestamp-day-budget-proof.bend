import Base
import ./pure.bend as T
import ./timestamp-clock-proof.bend as C
import ./timestamp-clock-pack-proof.bend as P
import ./timestamp-word-value-proof.bend as W
import ./civil-capacity-proof.bend as Pow
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def day_positive() -> N.lt(0n,Nat.mul(Nat.mul(24n,60n),60n)):
  C.positive_product(Nat.mul(24n,60n),60n,C.positive_product(24n,60n,{==},{==}),{==})

def day_bound() -> N.le(Nat.mul(Nat.mul(24n,60n),60n),L.pow2(17n)):
  C.factors(Nat.mul(24n,60n),60n,11n,6n,17n,C.factors(24n,60n,5n,6n,11n,{==},{==},{==}),{==},{==})

def lift_limit(+x: Nat,+m: Nat,+p: Nat,+h: Nat,small: N.lt(x,Nat.mul(m,p)),wide: N.le(Nat.mul(m,p),h)) -> N.lt(x,h):
  N.lt_of_lt_of_le(x,Nat.mul(m,p),h,small,wide)

def limit(+a: Nat,+v: Nat,+p: Nat,+m: Nat,+h: Nat,ma: N.lt(a,m),vr: N.lt(v,p),bound: N.le(Nat.mul(m,p),h)) ->
  N.lt(P.natural(a,v,p),h):
  lift_limit(P.natural(a,v,p),m,p,h,P.bound(a,v,p,m,ma,vr),bound)

def packed_bound(+p: Nat,small: N.le(p,L.pow2(17n))) -> N.le(Nat.mul(L.pow2(32n),p),L.pow2(63n)):
  +r = Nat.mul(L.pow2(32n),p)
  +e = C.factors(L.pow2(32n),p,32n,17n,49n,N.le_refl(L.pow2(32n)),small,{==})
  N.le_trans(r,L.pow2(49n),L.pow2(63n),e,Pow.power.grow.to(49n,14n,63n,{==}))

def clock_bound(+p: Nat,small: N.le(p,L.pow2(17n))) -> N.lt(p,L.pow2(63n)):
  N.lt_of_le_of_lt(p,L.pow2(17n),L.pow2(63n),small,
    N.lt_of_le_of_lt(L.pow2(17n),L.pow2(62n),L.pow2(63n),Pow.power.grow.to(17n,45n,62n,{==}),Pow.power.strict(62n,63n,{==})))

def difference(+z: U32,+e: U32,q: N.le(U32.to_nat(e),U32.to_nat(z))) ->
  {Word.to_nat(64n,Word.sub(64n,W.bits(T.i64(z)),W.bits(T.i64(e)))) == Nat.sub(U32.to_nat(z),U32.to_nat(e)) : Nat}:
  W.sub(64n,W.bits(T.i64(z)),W.bits(T.i64(e)),U32.to_nat(z),U32.to_nat(e),W.i32(z),W.i32(e),q)

def difference_bound(+a: U32,+b: U32) -> N.lt(Nat.sub(U32.to_nat(a),U32.to_nat(b)),L.pow2(32n)):
  N.lt_of_le_of_lt(Nat.sub(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(a),L.pow2(32n),N.sub_le(U32.to_nat(a),U32.to_nat(b)),L.u32_to_nat_lt(a))

def sub_positive(+x: Nat,+y: Nat,+h: N.lt(y,x)) -> N.lt(0n,Nat.sub(x,y)):
  +d = Nat.sub(x,y)
  N.lt_of_add_lt_add_right(0n,d,y,(%Equal.sym(Nat,Nat.add(d,y),x,N.sub_add_cancel(x,y,N.le_of_lt(y,x,h))) : N.lt(y,_); h))

def sub_strict(+x: Nat,+y: Nat,p: N.lt(0n,y),h: N.le(y,x)) -> N.lt(Nat.sub(x,y),x):
  +d = Nat.sub(x,y)
  N.lt_of_add_lt_add_right(d,x,y,(%Equal.sym(Nat,Nat.add(d,y),x,N.sub_add_cancel(x,y,h)) : N.lt(_,Nat.add(x,y));
    %N.add_zero(x) : N.lt(_,Nat.add(x,y)); N.add_lt_add_left(0n,y,x,p)))
