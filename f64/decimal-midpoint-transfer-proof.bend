import Base
import ./decimal-print-interval-proof.bend as Order
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-retained-proof.bend as Scale
import ./trunc-proof.bend as Trunc
import bend-mathlib@0.8.0.0/nat.bend as N

def below(+even: Bool,+a: Nat,+b: Nat) -> Type: {Order.below(even,a,b) == True{} : Bool}

def lift(even: Bool,+a: Nat,+b: Nat,+p: Nat,pos: N.lt(0n,p),h: below(even,a,b)) -> below(even,Nat.mul(a,p),Nat.mul(b,p)):
  match even:
    case True{}: N.mul_le_mul_right(a,b,p,h)
    case False{}: Scale.scale_strict(a,b,p,pos,h)

def weak_cancel(ok: Bool,+a: Nat,+b: Nat,+p: Nat,pos: N.lt(0n,p),check: {Nat.is_le(a,b) == ok : Bool},
    h: N.le(Nat.mul(a,p),Nat.mul(b,p))) -> N.le(a,b):
  match ok:
    case True{}: check
    case False{}:
      +x = Nat.mul(a,p)
      +y = Nat.mul(b,p)
      +contradiction = Scale.scale_strict(b,a,p,pos,N.lt_of_not_le(a,b,check))
      Empty.absurd(N.le(a,b),Trunc.false_true(Equal.trans(Bool,False{},Nat.is_lt(y,x),True{},
        Equal.sym(Bool,Nat.is_lt(y,x),False{},N.not_lt_of_le(x,y,h)),contradiction)))

def cancel(even: Bool,+a: Nat,+b: Nat,+p: Nat,pos: N.lt(0n,p),h: below(even,Nat.mul(a,p),Nat.mul(b,p))) -> below(even,a,b):
  match even:
    case True{}: weak_cancel(Nat.is_le(a,b),a,b,p,pos,{==},h)
    case False{}: N.lt_of_mul_lt_mul_right(a,b,p,h)

def transport(+even: Bool,+a: Nat,+b: Nat,+c: Nat,+d: Nat,l: {a == c : Nat},r: {b == d : Nat},h: below(even,a,b)) -> below(even,c,d):
  %l : below(even,_,d)
  %r : below(even,a,_)
  h

def swap(+a: Nat,+b: Nat,+c: Nat) -> {Nat.mul(Nat.mul(a,b),c) == Nat.mul(Nat.mul(a,c),b) : Nat}:
  +u = Nat.mul(b,c)
  +v = Nat.mul(c,b)
  +x = Nat.mul(Nat.mul(a,b),c)
  +y = Nat.mul(Nat.mul(a,c),b)
  Equal.trans(Nat,x,Nat.mul(a,u),y,N.mul_assoc(a,b,c),
    Equal.trans(Nat,Nat.mul(a,u),Nat.mul(a,v),y,Equal.cong(Nat,Nat,j => Nat.mul(a,j),u,v,N.mul_comm(b,c)),
      Equal.sym(Nat,y,Nat.mul(a,v),N.mul_assoc(a,c,b))))

def derived(+s: Nat,+old: Nat,+od: Nat,+new: Nat,+nd: Nat,eq: {Nat.mul(new,od) == Nat.mul(old,nd) : Nat}) ->
    {Nat.mul(Nat.mul(old,s),nd) == Nat.mul(Nat.mul(new,s),od) : Nat}:
  +a = Nat.mul(old,nd)
  +b = Nat.mul(new,od)
  +last = Nat.mul(Nat.mul(new,s),od)
  Equal.trans(Nat,Nat.mul(Nat.mul(old,s),nd),Nat.mul(a,s),last,swap(old,s,nd),
    Equal.trans(Nat,Nat.mul(a,s),Nat.mul(b,s),last,
      Equal.cong(Nat,Nat,j => Nat.mul(j,s),a,b,Equal.sym(Nat,b,a,eq)),swap(new,od,s)))

def sum_cong(+a: Nat,+b: Nat,+c: Nat,+d: Nat,left: {a == c : Nat},right: {b == d : Nat}) -> {Nat.add(a,b) == Nat.add(c,d) : Nat}:
  Equal.trans(Nat,Nat.add(a,b),Nat.add(c,b),Nat.add(c,d),
    Equal.cong(Nat,Nat,j => Nat.add(j,b),a,c,left),Equal.cong(Nat,Nat,j => Nat.add(c,j),b,d,right))

def first(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+old: Nat,+od: Nat,+new: Nat,+nd: Nat,
    o_pos: N.lt(0n,od),n_pos: N.lt(0n,nd),eq: {Nat.mul(new,od) == Nat.mul(old,nd) : Nat},
    inside: below(even,Nat.mul(r,od),Nat.add(Nat.mul(old,s),Nat.mul(mm,od)))) ->
    below(even,Nat.mul(r,nd),Nat.add(Nat.mul(new,s),Nat.mul(mm,nd))):
  +a = Nat.mul(r,od)
  +b = Nat.add(Nat.mul(old,s),Nat.mul(mm,od))
  +c = Nat.mul(r,nd)
  +d = Nat.add(Nat.mul(new,s),Nat.mul(mm,nd))
  +b0 = Nat.mul(old,s)
  +b1 = Nat.mul(mm,od)
  +d0 = Nat.mul(new,s)
  +d1 = Nat.mul(mm,nd)
  +e = Equal.trans(Nat,Nat.mul(b,nd),Nat.add(Nat.mul(b0,nd),Nat.mul(b1,nd)),Nat.mul(d,od),N.add_mul(b0,b1,nd),
    Equal.trans(Nat,Nat.add(Nat.mul(b0,nd),Nat.mul(b1,nd)),Nat.add(Nat.mul(d0,od),Nat.mul(d1,od)),Nat.mul(d,od),
      sum_cong(Nat.mul(b0,nd),Nat.mul(b1,nd),Nat.mul(d0,od),Nat.mul(d1,od),derived(s,old,od,new,nd,eq),swap(mm,od,nd)),
      Equal.sym(Nat,Nat.mul(d,od),Nat.add(Nat.mul(d0,od),Nat.mul(d1,od)),N.add_mul(d0,d1,od))))
  cancel(even,c,d,od,o_pos,transport(even,Nat.mul(a,nd),Nat.mul(b,nd),Nat.mul(c,od),Nat.mul(d,od),swap(r,od,nd),e,
    lift(even,a,b,nd,n_pos,inside)))

def second(+even: Bool,+r: Nat,+s: Nat,+mp: Nat,+old: Nat,+od: Nat,+new: Nat,+nd: Nat,
    o_pos: N.lt(0n,od),n_pos: N.lt(0n,nd),eq: {Nat.mul(new,od) == Nat.mul(old,nd) : Nat},
    inside: below(even,Nat.mul(old,s),Nat.add(Nat.mul(r,od),Nat.mul(mp,od)))) ->
    below(even,Nat.mul(new,s),Nat.add(Nat.mul(r,nd),Nat.mul(mp,nd))):
  +a = Nat.mul(old,s)
  +b = Nat.add(Nat.mul(r,od),Nat.mul(mp,od))
  +c = Nat.mul(new,s)
  +d = Nat.add(Nat.mul(r,nd),Nat.mul(mp,nd))
  +b0 = Nat.mul(r,od)
  +b1 = Nat.mul(mp,od)
  +d0 = Nat.mul(r,nd)
  +d1 = Nat.mul(mp,nd)
  +e = Equal.trans(Nat,Nat.mul(b,nd),Nat.add(Nat.mul(b0,nd),Nat.mul(b1,nd)),Nat.mul(d,od),N.add_mul(b0,b1,nd),
    Equal.trans(Nat,Nat.add(Nat.mul(b0,nd),Nat.mul(b1,nd)),Nat.add(Nat.mul(d0,od),Nat.mul(d1,od)),Nat.mul(d,od),
      sum_cong(Nat.mul(b0,nd),Nat.mul(b1,nd),Nat.mul(d0,od),Nat.mul(d1,od),swap(r,od,nd),swap(mp,od,nd)),
      Equal.sym(Nat,Nat.mul(d,od),Nat.add(Nat.mul(d0,od),Nat.mul(d1,od)),N.add_mul(d0,d1,od))))
  cancel(even,c,d,od,o_pos,transport(even,Nat.mul(a,nd),Nat.mul(b,nd),Nat.mul(c,od),Nat.mul(d,od),derived(s,old,od,new,nd,eq),e,
    lift(even,a,b,nd,n_pos,inside)))

def exact(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+old: Nat,+od: Nat,+new: Nat,+nd: Nat,
    +o_pos: N.lt(0n,od),+n_pos: N.lt(0n,nd),+eq: {Nat.mul(new,od) == Nat.mul(old,nd) : Nat},
    inside: Mid.rational(even,r,s,mm,mp,old,od)) -> Mid.rational(even,r,s,mm,mp,new,nd):
  (lower,upper) = inside
  (first(even,r,s,mm,old,od,new,nd,o_pos,n_pos,eq,lower),second(even,r,s,mp,old,od,new,nd,o_pos,n_pos,eq,upper))
