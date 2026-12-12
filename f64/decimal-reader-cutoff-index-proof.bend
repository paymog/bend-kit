import Base
import ./decimal-reader-negative-scale-proof.bend as Scale
import ./trunc-proof.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def cancel_case(ordered: Bool,+a: Nat,+b: Nat,+k: Nat,t: {Nat.is_le(a,b) == ordered : Bool},h: N.le(Nat.add(a,k),Nat.add(b,k))) -> N.le(a,b):
  match ordered:
    case True{}: t
    case False{}:
      +x = Nat.add(a,k)
      +y = Nat.add(b,k)
      +bad = N.not_lt_of_le(x,y,h)
      +lt = N.add_lt_add_right(b,a,k,N.lt_of_not_le(a,b,t))
      Empty.absurd(N.le(a,b),T.false_true(Equal.trans(Bool,False{},Nat.is_lt(y,x),True{},Equal.sym(Bool,Nat.is_lt(y,x),False{},bad),lt)))

def cancel(+a: Nat,+b: Nat,+k: Nat,h: N.le(Nat.add(a,k),Nat.add(b,k))) -> N.le(a,b):
  cancel_case(Nat.is_le(a,b),a,b,k,{==},h)

def neg_sum(+d: Nat,+e: Nat,+m: Nat,+bias: Nat,word: {Nat.add(e,m) == bias : Nat}) ->
    {Nat.add(Nat.add(d,e),m) == Nat.add(d,bias) : Nat}:
  Equal.trans(Nat,Nat.add(Nat.add(d,e),m),Nat.add(d,Nat.add(e,m)),Nat.add(d,bias),N.add_assoc(d,e,m),
    Equal.cong(Nat,Nat,x => Nat.add(d,x),Nat.add(e,m),bias,word))

def neg_low(+d: Nat,+e: Nat,+m: Nat,+bias: Nat,+lo: Nat,+span: Nat,
    index: {Nat.add(e,m) == bias : Nat},edge: {Nat.add(lo,span) == bias : Nat},extent: N.le(m,Nat.add(d,span))) -> N.le(lo,Nat.add(d,e)):
  +a = Nat.add(lo,m)
  +b = Nat.add(lo,Nat.add(d,span))
  +c = Nat.add(Nat.add(lo,d),span)
  +z = Nat.add(Nat.add(d,e),m)
  +eq : {b == z : Nat} = Equal.trans(Nat,b,c,z,Equal.sym(Nat,c,b,N.add_assoc(lo,d,span)),
    Equal.trans(Nat,c,Nat.add(Nat.add(lo,span),d),z,Scale.swapped(lo,d,span),
      Equal.trans(Nat,Nat.add(Nat.add(lo,span),d),Nat.add(bias,d),z,Equal.cong(Nat,Nat,t => Nat.add(t,d),Nat.add(lo,span),bias,edge),
        Equal.trans(Nat,Nat.add(bias,d),Nat.add(d,bias),z,N.add_comm(bias,d),Equal.sym(Nat,z,Nat.add(d,bias),neg_sum(d,e,m,bias,index))))))
  cancel(lo,Nat.add(d,e),m,(%eq : N.le(a,_); N.add_le_add_left(m,Nat.add(d,span),lo,extent)))

def neg_high(+d: Nat,+e: Nat,+m: Nat,+bias: Nat,+hi: Nat,+span: Nat,
    index: {Nat.add(e,m) == bias : Nat},edge: {Nat.add(bias,span) == hi : Nat},extent: N.le(d,Nat.add(m,span))) -> N.le(Nat.add(d,e),hi):
  +x = Nat.add(Nat.add(d,e),m)
  +y = Nat.add(d,bias)
  +b = Nat.add(Nat.add(m,span),bias)
  +c = Nat.add(m,Nat.add(span,bias))
  +z = Nat.add(hi,m)
  +eq : {b == z : Nat} = Equal.trans(Nat,b,c,z,N.add_assoc(m,span,bias),
    Equal.trans(Nat,c,Nat.add(m,Nat.add(bias,span)),z,Equal.cong(Nat,Nat,p => Nat.add(m,p),Nat.add(span,bias),Nat.add(bias,span),N.add_comm(span,bias)),
      Equal.trans(Nat,Nat.add(m,Nat.add(bias,span)),Nat.add(m,hi),z,Equal.cong(Nat,Nat,p => Nat.add(m,p),Nat.add(bias,span),hi,edge),N.add_comm(m,hi))))
  cancel(Nat.add(d,e),hi,m,
    (%Equal.sym(Nat,x,y,neg_sum(d,e,m,bias,index)) : N.le(_,z); %eq : N.le(y,_); N.add_le_add_right(d,Nat.add(m,span),bias,extent)))

def pos_range(+d: Nat,+e: Nat,+k: Nat,+bias: Nat,+lo: Nat,+hi: Nat,+span: Nat,
    index: {e == Nat.add(bias,k) : Nat},low: N.le(lo,bias),edge: {Nat.add(bias,span) == hi : Nat},extent: N.le(Nat.add(d,k),span)) ->
    N.le(lo,Nat.add(d,e)) & N.le(Nat.add(d,e),hi):
  +s = Nat.add(d,k)
  +x = Nat.add(d,e)
  +y = Nat.add(d,Nat.add(bias,k))
  +eq : {x == Nat.add(bias,s) : Nat} = Equal.trans(Nat,x,y,Nat.add(bias,s),
    Equal.cong(Nat,Nat,z => Nat.add(d,z),e,Nat.add(bias,k),index),
    Equal.trans(Nat,y,Nat.add(Nat.add(d,bias),k),Nat.add(bias,s),Equal.sym(Nat,Nat.add(Nat.add(d,bias),k),y,N.add_assoc(d,bias,k)),
      Equal.trans(Nat,Nat.add(Nat.add(d,bias),k),Nat.add(Nat.add(bias,d),k),Nat.add(bias,s),
        Equal.cong(Nat,Nat,z => Nat.add(z,k),Nat.add(d,bias),Nat.add(bias,d),N.add_comm(d,bias)),N.add_assoc(bias,d,k))))
  ((%Equal.sym(Nat,x,Nat.add(bias,s),eq) : N.le(lo,_); N.le_trans(lo,bias,Nat.add(bias,s),low,N.le_add_right(bias,s))),
    (%Equal.sym(Nat,x,Nat.add(bias,s),eq) : N.le(_,hi); %edge : N.le(Nat.add(bias,s),_); N.add_le_add_left(s,span,bias,extent)))
