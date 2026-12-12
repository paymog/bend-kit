import Base
import ./f64.bend as F
import ./add-limb-sub-proof.bend as Word
import ./decimal-quotient-word-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ./trunc-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Ordered(smaller: Bool,+x: Nat,+y: Nat) -> Data:
  match smaller:
    case True{}: N.lt(x,y)
    case False{}: N.le(y,x)

def eq_at(+x: U32,+y: U32,e: {U32.is_eq(x,y) == True{} : Bool}) -> {U32.to_nat(x) == U32.to_nat(y) : Nat}:
  N.eq_of_is_eq(U32.to_nat(x),U32.to_nat(y),(%L.u32_is_eq_nat(x,y) : {_ == True{} : Bool}; e))

def strict_reverse(test: Bool,+x: Nat,+y: Nat,+le: N.le(y,x),diff: {Nat.is_eq(x,y) == False{} : Bool},flag: {Nat.is_lt(y,x) == test : Bool}) -> N.lt(y,x):
  match test:
    case True{}: flag
    case False{}:
      +eq = N.le_antisymm(x,y,N.le_of_not_lt(y,x,flag),le)
      +bad : {Nat.is_eq(y,y) == False{} : Bool} = (%eq : {Nat.is_eq(_,y) == False{} : Bool}; diff)
      Empty.absurd(N.lt(y,x),T.false_true(Equal.trans(Bool,False{},Nat.is_eq(y,y),True{},Equal.sym(Bool,Nat.is_eq(y,y),False{},bad),N.is_eq_refl(y))))

def word_reverse(+x: U32,+y: U32,low: {U32.is_lt(x,y) == False{} : Bool},eq: {U32.is_eq(x,y) == False{} : Bool}) -> N.lt(U32.to_nat(y),U32.to_nat(x)):
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  strict_reverse(Nat.is_lt(b,a),a,b,Word.le(x,y,low),(%L.u32_is_eq_nat(x,y) : {_ == False{} : Bool}; eq),{==})

def rise(+base: Nat,+x: Nat,+y: Nat,+u: Nat,+v: Nat,fit: N.lt(u,base),low: N.lt(x,y)) -> N.lt(W.push(base,x,u),W.push(base,y,v)):
  +x0 = Nat.mul(x,base)
  +x1 = Nat.mul(1n+x,base)
  +y0 = Nat.mul(y,base)
  +l = W.push(base,x,u)
  +r = W.push(base,y,v)
  +dist = N.add_mul(1n,x,base)
  +raw = Nat.add(Nat.mul(1n,base),x0)
  +next : N.lt(l,x1) = (%Equal.sym(Nat,x1,raw,dist) : N.lt(l,_);
    %Equal.sym(Nat,Nat.mul(1n,base),base,N.one_mul(base)) : N.lt(l,Nat.add(_,x0));
    %N.add_comm(x0,base) : N.lt(l,_); N.add_lt_add_left(u,base,x0,fit))
  N.lt_of_lt_of_le(l,x1,r,next,N.le_trans(x1,y0,r,N.mul_le_mul_right(1n+x,y,base,N.succ_le_of_lt(x,y,low)),N.le_add_right(y0,v)))

def same_hi(less: Bool,+base: Nat,+ah: Nat,+al: U32,+bh: Nat,+bl: U32,
    eq: {ah == bh : Nat},test: {U32.is_lt(al,bl) == less : Bool}) ->
    Ordered(less,W.push(base,ah,U32.to_nat(al)),W.push(base,bh,U32.to_nat(bl))):
  match less:
    case True{}:
      %eq : N.lt(W.push(base,ah,U32.to_nat(al)),W.push(base,_,U32.to_nat(bl)))
      N.add_lt_add_left(U32.to_nat(al),U32.to_nat(bl),Nat.mul(ah,base),Word.lt(al,bl,test))
    case False{}:
      %eq : N.le(W.push(base,_,U32.to_nat(bl)),W.push(base,ah,U32.to_nat(al)))
      N.add_le_add_left(U32.to_nat(bl),U32.to_nat(al),Nat.mul(ah,base),Word.le(al,bl,test))

def high_eq(eq: Bool,+base: Nat,+a: U32,+al: U32,+b: U32,+bl: U32,word: {L.pow2(32n) == base : Nat},
    ge: {U32.is_lt(a,b) == False{} : Bool},test: {U32.is_eq(a,b) == eq : Bool}) ->
    Ordered(F.mag.eq(eq,al,bl),W.push(base,U32.to_nat(a),U32.to_nat(al)),W.push(base,U32.to_nat(b),U32.to_nat(bl))):
  match eq:
    case True{}: same_hi(U32.is_lt(al,bl),base,U32.to_nat(a),al,U32.to_nat(b),bl,eq_at(a,b,test),{==})
    case False{}:
      +x = W.push(base,U32.to_nat(a),U32.to_nat(al))
      +y = W.push(base,U32.to_nat(b),U32.to_nat(bl))
      N.le_of_lt(y,x,rise(base,U32.to_nat(b),U32.to_nat(a),U32.to_nat(bl),U32.to_nat(al),Large.limb_room(base,bl,word),word_reverse(a,b,ge,test)))

def high_lt(less: Bool,+base: Nat,+a: U32,+al: U32,+b: U32,+bl: U32,word: {L.pow2(32n) == base : Nat},
    test: {U32.is_lt(a,b) == less : Bool}) ->
    Ordered(F.mag.hi(less,U32.is_eq(a,b),al,bl),W.push(base,U32.to_nat(a),U32.to_nat(al)),W.push(base,U32.to_nat(b),U32.to_nat(bl))):
  match less:
    case True{}: rise(base,U32.to_nat(a),U32.to_nat(b),U32.to_nat(al),U32.to_nat(bl),Large.limb_room(base,al,word),Word.lt(a,b,test))
    case False{}: high_eq(U32.is_eq(a,b),base,a,al,b,bl,word,test,{==})
