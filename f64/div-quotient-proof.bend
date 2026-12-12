import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-retained-proof.bend as Order
import ./div-restoring-step-proof.bend as Step
import ./div-restoring-proof.bend as Run
import ./decimal-fast-capacity-proof.bend as Cap
import ./decimal-fast-cache-product-proof.bend as Product
import ./div-input-proof.bend as Input
import ./restoring-prefix-proof.bend as Prefix
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def power_product(+a: Nat,+b: Nat,+c: Nat,+x: Nat,+y: Nat,xe: {L.pow2(a) == x : Nat},ye: {L.pow2(b) == y : Nat},
    sum: {Nat.add(a,b) == c : Nat}) -> {L.pow2(c) == Nat.mul(x,y) : Nat}:
  Cap.mul_power(a,b,c,x,y,xe,ye,sum)

def room_at(+base: Nat,+half: Nat,+capacity: Nat,
    eq: {capacity == Nat.mul(Nat.mul(half,base),Product.block(base)) : Nat}) -> {capacity == Q.room(half,base) : Nat}:
  %N.mul_assoc_sym(Nat.mul(half,base),base,base) : {capacity == _ : Nat}
  eq

def room(+base: Nat,+half: Nat,+w: {L.pow2(32n) == base : Nat},h: {L.pow2(31n) == half : Nat}) ->
    {L.pow2(127n) == Q.room(half,base) : Nat}:
  +block = Cap.block_at(base,L.pow2(64n),Cap.full(base,w))
  +lower = Cap.lower(base,half,w,h,block)
  room_at(base,half,L.pow2(127n),lower)

def guard(+a: Nat,+d: Nat,+base: Nat,+half: Nat,+scale: Nat,+w: {L.pow2(32n) == base : Nat},
    +h: {L.pow2(31n) == half : Nat},+s: {L.pow2(116n) == scale : Nat},fit: N.lt(a,L.pow2(53n)),low: N.le(L.pow2(52n),d)) ->
    N.lt(Nat.mul(a,scale),Nat.mul(Q.room(half,base),d)):
  +sp : N.lt(0n,scale) = (%s : N.lt(0n,_); Field.pow2_pos(116n))
  +x = Nat.mul(a,scale)
  +m = Nat.mul(L.pow2(53n),scale)
  +bound : N.lt(x,L.pow2(169n)) = (%Equal.sym(Nat,L.pow2(169n),m,power_product(53n,116n,169n,L.pow2(53n),scale,{==},s,{==})) : N.lt(x,_); Order.scale_strict(a,L.pow2(53n),scale,sp,fit))
  +q = Q.room(half,base)
  +target = Nat.mul(q,d)
  +threshold : N.le(L.pow2(179n),target) =
    (%Equal.sym(Nat,L.pow2(179n),Nat.mul(q,L.pow2(52n)),power_product(127n,52n,179n,q,L.pow2(52n),room(base,half,w,h),{==},{==})) : N.le(_,target);
     N.mul_le_mul_left(L.pow2(52n),d,q,low))
  N.lt_of_lt_of_le(x,L.pow2(179n),target,N.lt_trans(x,L.pow2(169n),L.pow2(179n),bound,Field.pow2_lt(169n,179n,{==})),threshold)

def divisor_room(+base: Nat,+half: Nat,+d: Nat,w: {L.pow2(32n) == base : Nat},h: {L.pow2(31n) == half : Nat},fit: N.lt(d,L.pow2(53n))) ->
    N.le(d,Nat.mul(half,base)):
  +eq = power_product(31n,32n,63n,half,base,h,w,{==})
  %eq : N.le(d,_)
  N.le_trans(d,L.pow2(53n),L.pow2(63n),N.le_of_lt(d,L.pow2(53n),fit),N.le_of_lt(L.pow2(53n),L.pow2(63n),Field.pow2_lt(53n,63n,{==})))

def start_at(+base: Nat,+half: Nat,+scale: Nat,+a: F.W2,+d: F.W2,+w: {L.pow2(32n) == base : Nat},
    +h: {L.pow2(31n) == half : Nat},+s: {L.pow2(116n) == scale : Nat},
    +init: N.lt(Nat.mul(W.rank(base,a),scale),L.pow2(169n)),+d_pos: N.lt(0n,W.rank(base,d)),
    small: N.le(W.rank(base,d),Nat.mul(half,base)),cap: N.lt(Nat.mul(W.rank(base,a),scale),Nat.mul(Q.room(half,base),W.rank(base,d)))) ->
    Run.Output(base,W.rank(base,d),Nat.mul(W.rank(base,a),scale),F.div.q(a,d)):
  +x = Nat.mul(W.rank(base,a),scale)
  +D = W.rank(base,d)
  +zero : F.Step = F.Step{F.W2{0,0},F.W4{0,0,0,0}}
  +size : N.le(169n,base) = (%w : N.le(169n,_); N.le_trans(169n,L.pow2(8n),L.pow2(32n),{==},N.le_of_lt(L.pow2(8n),L.pow2(32n),Field.pow2_lt(8n,32n,{==}))))
  +position : N.lt(0n,base) = (%w : N.lt(0n,_); Field.pow2_pos(32n))
  +invariant : Step.State(base,D,Nat.div(x,L.pow2(169n)),zero) =
    (%Equal.sym(Nat,Nat.div(x,L.pow2(169n)),0n,Prefix.below(x,L.pow2(169n),Field.pow2_pos(169n),init)) : Step.State(base,D,_,zero);
     ({==},d_pos))
  Run.run(169n,base,half,d,a,x,zero,w,h,position,small,cap,Input.source(169n,a,base,scale,w,s,size),invariant)

def exact(+base: Nat,+half: Nat,+scale: Nat,+a: F.W2,+d: F.W2,+w: {L.pow2(32n) == base : Nat},
    +h: {L.pow2(31n) == half : Nat},+s: {L.pow2(116n) == scale : Nat},+ac: N.lt(W.rank(base,a),L.pow2(53n)),
    +lo: N.le(L.pow2(52n),W.rank(base,d)),dc: N.lt(W.rank(base,d),L.pow2(53n))) ->
    Run.Output(base,W.rank(base,d),Nat.mul(W.rank(base,a),scale),F.div.q(a,d)):
  +A = W.rank(base,a)
  +D = W.rank(base,d)
  +x = Nat.mul(A,scale)
  +limit = Nat.mul(L.pow2(53n),scale)
  +init : N.lt(x,L.pow2(169n)) =
    (%Equal.sym(Nat,L.pow2(169n),limit,power_product(53n,116n,169n,L.pow2(53n),scale,{==},s,{==})) : N.lt(x,_);
     Order.scale_strict(A,L.pow2(53n),scale,(%s : N.lt(0n,_); Field.pow2_pos(116n)),ac))
  start_at(base,half,scale,a,d,w,h,s,init,N.lt_of_lt_of_le(0n,L.pow2(52n),D,Field.pow2_pos(52n),lo),
    divisor_room(base,half,D,w,h,dc),guard(A,D,base,half,scale,w,h,s,ac,lo))
