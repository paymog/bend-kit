import Base
import ./decimal-positive-cut-proof.bend as Power
import ./decimal-log-bound-proof.bend as Log
import ./decimal-retained-proof.bend as Round
import ./trunc-proof.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def index_lt_at(small: Bool,+a: Nat,+b: Nat,+radix: Nat,pos: N.lt(0n,radix),test: {Nat.is_lt(a,b) == small : Bool},
    fit: N.lt(Nat.pow(radix,a),Nat.pow(radix,b))) -> N.lt(a,b):
  match small:
    case True{}: test
    case False{}:
      +x = Nat.pow(radix,a)
      +y = Nat.pow(radix,b)
      +le = Power.power_mono(b,a,radix,pos,N.le_of_not_lt(a,b,test))
      Empty.absurd(N.lt(a,b),T.false_true(Equal.trans(Bool,False{},Nat.is_lt(x,y),True{},Equal.sym(Bool,Nat.is_lt(x,y),False{},N.not_lt_of_le(y,x,le)),fit)))

def index_lt(+a: Nat,+b: Nat,+radix: Nat,pos: N.lt(0n,radix),fit: N.lt(Nat.pow(radix,a),Nat.pow(radix,b))) -> N.lt(a,b):
  index_lt_at(Nat.is_lt(a,b),a,b,radix,pos,{==},fit)

def negative_low(+digits: Nat,+exp: Nat,+edge: Nat,+coef: Nat,+tiny: Nat,
    small: N.lt(coef,Nat.pow(10n,digits)),bound: N.le(Nat.pow(10n,exp),Nat.mul(coef,tiny)),
    extent: N.le(tiny,Nat.pow(10n,1n+edge)),tp: N.lt(0n,tiny)) -> N.le(exp,Nat.add(digits,edge)):
  +d = Nat.pow(10n,exp)
  +r = Nat.pow(10n,digits)
  +m = Nat.pow(10n,1n+edge)
  +p = Nat.mul(coef,tiny)
  +q = Nat.mul(r,tiny)
  +s = Nat.mul(r,m)
  +lim = Nat.add(digits,1n+edge)
  +at : N.lt(d,Nat.pow(10n,lim)) = (%Equal.sym(Nat,Nat.pow(10n,lim),s,Log.add_pow(digits,1n+edge,10n)) : N.lt(d,_);
    N.lt_of_le_of_lt(d,p,s,bound,N.lt_of_lt_of_le(p,q,s,Round.scale_strict(coef,r,tiny,tp,small),N.mul_le_mul_left(tiny,m,r,extent))))
  N.le_of_lt_succ(exp,Nat.add(digits,edge),(%N.add_succ(digits,edge) : N.lt(exp,_); index_lt(exp,lim,10n,{==},at)))

def negative_high(+digits0: Nat,+exp: Nat,+edge: Nat,+coef: Nat,+huge: Nat,
    large: N.le(Nat.pow(10n,digits0),coef),bound: N.lt(coef,Nat.mul(Nat.pow(10n,exp),huge)),
    extent: N.le(huge,Nat.pow(10n,edge))) -> N.le(1n+digits0,Nat.add(exp,edge)):
  +p = Nat.pow(10n,digits0)
  +d = Nat.pow(10n,exp)
  +q = Nat.mul(d,huge)
  +s = Nat.mul(d,Nat.pow(10n,edge))
  +lim = Nat.add(exp,edge)
  +at : N.lt(p,Nat.pow(10n,lim)) = (%Equal.sym(Nat,Nat.pow(10n,lim),s,Log.add_pow(exp,edge,10n)) : N.lt(p,_);
    N.lt_of_le_of_lt(p,coef,s,large,N.lt_of_lt_of_le(coef,q,s,bound,N.mul_le_mul_left(huge,Nat.pow(10n,edge),d,extent))))
  N.succ_le_of_lt(digits0,lim,index_lt(digits0,lim,10n,{==},at))

def positive_high(+digits0: Nat,+exp: Nat,+edge: Nat,+coef: Nat,+huge: Nat,
    large: N.le(Nat.pow(10n,digits0),coef),bound: N.lt(Nat.mul(coef,Nat.pow(10n,exp)),huge),
    extent: N.le(huge,Nat.pow(10n,edge))) -> N.le(Nat.add(1n+digits0,exp),edge):
  +d = Nat.pow(10n,exp)
  +p = Nat.pow(10n,digits0)
  +q = Nat.mul(coef,d)
  +a = Nat.add(digits0,exp)
  +r = Nat.mul(p,d)
  +z = Nat.pow(10n,edge)
  +fit : N.lt(Nat.pow(10n,a),z) = (%Equal.sym(Nat,Nat.pow(10n,a),r,Log.add_pow(digits0,exp,10n)) : N.lt(_,z);
    N.lt_of_le_of_lt(r,q,z,N.mul_le_mul_right(p,coef,d,large),N.lt_of_lt_of_le(q,huge,z,bound,extent)))
  N.succ_le_of_lt(a,edge,index_lt(a,edge,10n,{==},fit))
