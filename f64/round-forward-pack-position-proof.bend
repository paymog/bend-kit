import Base
import ./f64.bend as F
import ./decimal-printer-fields-proof.bend as Fields
import ./round-significand-proof.bend as Sig
import ./decimal-estimate-balance-proof.bend as Algebra
import bend-mathlib@0.8.0.0/nat.bend as N

def position(+k: Nat,+x: Nat,+t: Nat,+y: Nat,+q: Nat,+be: Nat,+mid: Nat,
    place: {Nat.add(x,t) == y : Nat},exp: {y == Nat.add(q,be) : Nat},bias: {Nat.add(k,q) == mid : Nat}) ->
    {Nat.add(Nat.add(k,x),t) == Nat.add(mid,be) : Nat}:
  +i = Nat.add(Nat.add(k,x),t)
  +j = Nat.add(k,Nat.add(x,t))
  +l = Nat.add(k,Nat.add(q,be))
  +u = Nat.add(Nat.add(k,q),be)
  +v = Nat.add(mid,be)
  +base = Equal.trans(Nat,Nat.add(x,t),y,Nat.add(q,be),place,exp)
  Equal.trans(Nat,i,j,v,N.add_assoc(k,x,t),Equal.trans(Nat,j,l,v,Equal.cong(Nat,Nat,a => Nat.add(k,a),Nat.add(x,t),Nat.add(q,be),base),
    Equal.trans(Nat,l,u,v,Equal.sym(Nat,u,l,N.add_assoc(k,q,be)),Equal.cong(Nat,Nat,a => Nat.add(a,be),Nat.add(k,q),mid,bias))))

def stationary(+k: Nat,+x: Nat,+t: Nat,+step: Nat,+q: Nat,+be: Nat,+mid: Nat,
    plus: {Nat.add(k,t) == step : Nat},exp: {x == Nat.add(q,be) : Nat},bias: {Nat.add(step,q) == mid : Nat}) ->
    {Nat.add(Nat.add(k,x),t) == Nat.add(mid,be) : Nat}:
  +a = Nat.add(Nat.add(k,x),t)
  +b = Nat.add(Nat.add(k,t),x)
  +c = Nat.add(step,x)
  +d = Nat.add(mid,be)
  +p = position(step,x,0n,x,q,be,mid,N.add_zero(x),exp,bias)
  +cast = Equal.trans(Nat,c,Nat.add(c,0n),d,N.add_zero_sym(c),p)
  Equal.trans(Nat,a,b,d,Algebra.sum_swap(k,x,t),Equal.trans(Nat,b,c,d,Equal.cong(Nat,Nat,u => Nat.add(u,x),Nat.add(k,t),step,plus),cast))

def and_false(left: Bool) -> {Bool.and(left,False{}) == False{} : Bool}:
  match left:
    case False{}: {==}
    case True{}: {==}

def not_near(+h: U32,+lo: U32,+e: U32,exp: {Fields.exponent(h) == e : U32},small: {U32.is_gt(e,1) == False{} : Bool}) ->
    {Fields.near(h,lo) == False{} : Bool}:
  +u = Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(lo))
  +v = U32.is_gt(Fields.exponent(h),1)
  +w = U32.is_gt(e,1)
  +p = Equal.trans(Bool,v,w,False{},Equal.cong(U32,Bool,x => U32.is_gt(x,1),Fields.exponent(h),e,exp),small)
  Equal.trans(Bool,Fields.near(h,lo),Bool.and(u,False{}),False{},Equal.cong(Bool,Bool,x => Bool.and(u,x),v,False{},p),and_false(u))
