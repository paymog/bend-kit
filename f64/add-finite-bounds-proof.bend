import Base
import ./f64.bend as F
import ./add-native-align-proof.bend as Align
import ./add-align-room-proof.bend as Room
import ./add-operand-order-proof.bend as Operand
import ./add-ordered-proof.bend as Ordered
import ./add-normalize-proof.bend as Norm
import ./decimal-nearest-proof.bend as W2
import ./decimal-quotient-word-proof.bend as W4
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-fast-capacity-proof.bend as Capacity
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-fast-floor-proof.bend as Strict
import ../bits/field-proof.bend as Field
import ./mul-exponent-proof.bend as Exp
import ./decimal-printer-packed-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def room_index(+e: Nat,+k: Nat) -> {1n+Nat.add(e,k) == Nat.add(e,1n+k) : Nat}:
  Equal.trans(Nat,1n+Nat.add(e,k),Nat.add(e,Nat.add(k,1n)),Nat.add(e,1n+k),
    Equal.trans(Nat,1n+Nat.add(e,k),Nat.add(Nat.add(e,k),1n),Nat.add(e,Nat.add(k,1n)),N.add_comm(1n,Nat.add(e,k)),N.add_assoc(e,k,1n)),
    Equal.cong(Nat,Nat,t => Nat.add(e,t),Nat.add(k,1n),1n+k,N.add_comm(k,1n)))

def exp_room(+base: Nat,+e: U32,word: {L.pow2(32n) == base : Nat},hi: N.le(U32.to_nat(e),U32.to_nat(6142))) -> N.lt(1n+Nat.add(U32.to_nat(e),127n),base):
  +x = U32.to_nat(e)
  +y = U32.to_nat(6142)
  +small : N.le(128n,y) = Equal.sym(Bool,U32.is_le(128,6142),Nat.is_le(U32.to_nat(128),y),L.u32_is_le_nat(128,6142))
  +le = Cast.le_left_at(1n+Nat.add(x,127n),Nat.add(x,128n),Nat.add(y,y),room_index(x,127n),N.add_le_add(x,128n,y,y,hi,small))
  N.lt_of_le_of_lt(1n+Nat.add(x,127n),Nat.add(y,y),base,le,Exp.pow_room(base,word))

def normal_lead(+base: Nat,+a: F.W2,+b: F.W2,+hidden: Nat,+maximum: Nat,
    block: {L.pow2(64n) == Nat.mul(base,base) : Nat},hidden_pow: {L.pow2(52n) == hidden : Nat},max_pow: {L.pow2(53n) == maximum : Nat},
    leading: N.le(hidden,W2.rank(base,a)),small: N.lt(W2.rank(base,b),maximum)) -> N.le(Nat.add(L.pow2(115n),W2.rank(base,b)),W4.rank(Align.extend(a),base)):
  +q = W2.rank(base,a)
  +m = W2.rank(base,b)
  +step = Nat.mul(base,base)
  +lower = Capacity.mul_power(52n,64n,116n,hidden,step,hidden_pow,block,{==})
  +m53 = Strict.lt_right_at(m,maximum,L.pow2(53n),Equal.sym(Nat,L.pow2(53n),maximum,max_pow),small)
  +bound = N.lt_trans(m,L.pow2(53n),L.pow2(115n),m53,Field.pow2_lt(53n,115n,{==}))
  +p = L.pow2(115n)
  +t = Nat.add(p,p)
  +sum = Equal.trans(Nat,t,Nat.double(p),L.pow2(116n),Equal.sym(Nat,Nat.double(p),t,N.double_eq_add(p)),Packed.power_double(115n))
  +floor = Cast.le_right_at(Nat.add(p,m),t,L.pow2(116n),sum,N.add_le_add_left(m,p,p,N.le_of_lt(m,p,bound)))
  +lead = Cast.le_left_at(L.pow2(116n),Nat.mul(hidden,step),Nat.mul(q,step),lower,N.mul_le_mul_right(hidden,q,step,leading))
  Cast.le_right_at(Nat.add(p,m),Nat.mul(q,step),W4.rank(Align.extend(a),base),
    Equal.sym(Nat,W4.rank(Align.extend(a),base),Nat.mul(q,step),Align.extended(base,a)),N.le_trans(Nat.add(p,m),L.pow2(116n),Nat.mul(q,step),floor,lead))

def lt_left(+a: Nat,+b: Nat,+c: Nat,eq: {a == b : Nat},h: N.lt(b,c)) -> N.lt(a,c):
  %Equal.sym(Nat,a,b,eq) : N.lt(_,c)
  h

def radix(+base: Nat,+maximum: Nat,+word: {L.pow2(32n) == base : Nat},+bp: N.lt(0n,base),
    square: {L.pow2(64n) == Wide.square(base) : Nat},cube: {L.pow2(96n) == Wide.cube(base) : Nat},+max_pow: {L.pow2(53n) == maximum : Nat}) -> Ordered.Radix<base,maximum>:
  +step = Nat.mul(base,base)
  +p = L.pow2(64n)
  +square_rank = Equal.trans(Nat,L.pow2(64n),Wide.square(base),step,square,{==})
  +below = Field.pow2_lt(53n,64n,{==})
  +spacing = Strict.lt_right_at(maximum,p,step,square_rank,lt_left(maximum,L.pow2(53n),p,Equal.sym(Nat,L.pow2(53n),maximum,max_pow),below))
  Ordered.Radix{word,bp,square_rank,spacing,Strict.lt_right_at(0n,p,step,square_rank,Field.pow2_pos(64n)),Room.arithmetic(base,step,maximum,Wide.capacity(base),word,square_rank,max_pow,cube,{==})}
