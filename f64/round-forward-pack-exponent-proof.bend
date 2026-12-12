import Base
import ./decimal-fast-floor-proof.bend as Strict
import ./decimal-cache-product-interval-proof.bend as Cast
import ./round-forward-pack-route-proof.bend as Route
import ./mul-exponent-proof.bend as Exp
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lt_word(+a: U32,+b: U32,test: {U32.is_lt(a,b) == True{} : Bool}) -> N.lt(U32.to_nat(a),U32.to_nat(b)):
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  Equal.trans(Bool,Nat.is_lt(x,y),U32.is_lt(a,b),True{},Equal.sym(Bool,U32.is_lt(a,b),Nat.is_lt(x,y),L.u32_is_lt_nat(a,b)),test)

def below_cut(+e: U32,+limit: U32,+n: Nat,+cut: Nat,index: {U32.to_nat(e) == n : Nat},cap: {U32.to_nat(limit) == cut : Nat},
    test: {U32.is_lt(e,limit) == True{} : Bool}) -> N.lt(n,cut):
  %index : N.lt(_,cut)
  %cap : N.lt(U32.to_nat(e),_)
  lt_word(e,limit,test)

def floor(+n: Nat,room: N.le(U32.to_nat(4097),n)) -> N.le(U32.to_nat(4096),n):
  N.le_trans(U32.to_nat(4096),U32.to_nat(4097),n,Exp.literal_le(4096,4097,{==}),room)

def finite_pos(+bias: Nat,+e: Nat,+be: Nat,location: {Nat.add(bias,be) == e : Nat},above: N.lt(bias,e)) -> N.lt(0n,be):
  +sum = Nat.add(bias,be)
  +first = Nat.add(bias,0n)
  +hi : N.lt(bias,sum) = (%Equal.sym(Nat,sum,e,location) : N.lt(bias,_); above)
  N.lt_of_add_lt_add_left(bias,0n,be,(%Equal.sym(Nat,first,bias,N.add_zero(bias)) : N.lt(_,sum); hi))

def replace_sum(+bias: Nat,+e: Nat,+be: Nat,location: {Nat.add(bias,be) == e : Nat}) -> {e == Nat.add(bias,be) : Nat}:
  Equal.sym(Nat,Nat.add(bias,be),e,location)

def absolute_ge(+bias: Nat,+e: Nat,+be: Nat,+cut: Nat,+at: Nat,location: {Nat.add(bias,be) == e : Nat},edge: {Nat.add(bias,cut) == at : Nat},
    high: N.le(cut,be)) -> N.le(at,e):
  Cast.le_right_at(at,Nat.add(bias,be),e,location,
    Cast.le_left_at(at,Nat.add(bias,cut),Nat.add(bias,be),Equal.sym(Nat,Nat.add(bias,cut),at,edge),N.add_le_add_left(cut,be,bias,high)))

def absolute_lt(+bias: Nat,+e: Nat,+be: Nat,+cut: Nat,+at: Nat,location: {Nat.add(bias,be) == e : Nat},edge: {Nat.add(bias,cut) == at : Nat},
    before: N.lt(be,cut)) -> N.lt(e,at):
  +x = Nat.add(bias,be)
  +y = Nat.add(bias,cut)
  +lt = Strict.lt_right_at(x,y,at,edge,N.add_lt_add_left(be,cut,bias,before))
  %location : N.lt(_,at)
  lt
