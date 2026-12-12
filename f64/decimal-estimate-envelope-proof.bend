import Base
import ./decimal-retained-proof.bend as Order
import ./trunc-proof.bend as Trunc
import bend-mathlib@0.8.0.0/nat.bend as N

def cancel_case(reverse: Bool,+a: Nat,+b: Nat,+unit: Nat,+pad: Nat,pos: N.lt(0n,unit),
    test: {Cmp.is_lt(Nat.cmp(b,a)) == reverse : Bool},scaled: N.le(Nat.add(Nat.mul(a,unit),pad),Nat.add(Nat.mul(b,unit),pad))) -> N.le(a,b):
  match reverse:
    case False{}: N.le_of_not_lt(b,a,test)
    case True{}:
      +x = Nat.mul(a,unit)
      +y = Nat.mul(b,unit)
      +p = Nat.add(x,pad)
      +q = Nat.add(y,pad)
      +h = N.add_lt_add_right(y,x,pad,Order.scale_strict(b,a,unit,pos,test))
      +bad = N.not_lt_of_le(p,q,scaled)
      Empty.absurd(N.le(a,b),Trunc.false_true(Equal.trans(Bool,False{},Cmp.is_lt(Nat.cmp(q,p)),True{},
        Equal.sym(Bool,Cmp.is_lt(Nat.cmp(q,p)),False{},bad),h)))

def cancel(+a: Nat,+b: Nat,+unit: Nat,+pad: Nat,pos: N.lt(0n,unit),
    scaled: N.le(Nat.add(Nat.mul(a,unit),pad),Nat.add(Nat.mul(b,unit),pad))) -> N.le(a,b):
  cancel_case(Cmp.is_lt(Nat.cmp(b,a)),a,b,unit,pad,pos,{==},scaled)

def distribute(+a: Nat,+b: Nat,+unit: Nat,+pad: Nat) ->
    {Nat.add(Nat.mul(Nat.add(a,b),unit),pad) == Nat.add(Nat.mul(a,unit),Nat.add(Nat.mul(b,unit),pad)) : Nat}:
  +x = Nat.mul(a,unit)
  +y = Nat.mul(b,unit)
  %Equal.sym(Nat,Nat.mul(Nat.add(a,b),unit),Nat.add(x,y),N.add_mul(a,b,unit)) : {Nat.add(_,pad) == Nat.add(x,Nat.add(y,pad)) : Nat}
  N.add_assoc(x,y,pad)

def lower(+q: Nat,+x: Nat,+u: Nat,+r: Nat,+e: Nat,+lo: Nat,+plus: Nat,pos: N.lt(0n,u),
    balance: {Nat.add(Nat.add(Nat.mul(q,u),r),e) == Nat.add(Nat.mul(x,u),plus) : Nat},
    room: N.le(Nat.add(Nat.mul(lo,u),Nat.add(r,e)),plus)) -> N.le(Nat.add(x,lo),q):
  +pad = Nat.add(r,e)
  +p = Nat.mul(x,u)
  +b = Nat.mul(q,u)
  +start = Nat.add(p,Nat.add(Nat.mul(lo,u),pad))
  +end = Nat.add(b,pad)
  +bridge = Equal.trans(Nat,end,Nat.add(Nat.add(b,r),e),Nat.add(p,plus),
    Equal.sym(Nat,Nat.add(Nat.add(b,r),e),end,N.add_assoc(b,r,e)),balance)
  +lift : N.le(Nat.add(Nat.mul(Nat.add(x,lo),u),pad),end) =
    (%Equal.sym(Nat,Nat.add(Nat.mul(Nat.add(x,lo),u),pad),start,distribute(x,lo,u,pad)) : N.le(_,end);
     %Equal.sym(Nat,end,Nat.add(p,plus),bridge) : N.le(start,_);
     N.add_le_add_left(Nat.add(Nat.mul(lo,u),pad),plus,p,room))
  cancel(Nat.add(x,lo),q,u,pad,pos,lift)

def upper(+q: Nat,+x: Nat,+u: Nat,+r: Nat,+e: Nat,+hi: Nat,+plus: Nat,pos: N.lt(0n,u),
    balance: {Nat.add(Nat.add(Nat.mul(q,u),r),e) == Nat.add(Nat.mul(x,u),plus) : Nat},
    room: N.le(plus,Nat.add(Nat.mul(hi,u),e))) -> N.le(q,Nat.add(x,hi)):
  +p = Nat.mul(x,u)
  +b = Nat.mul(q,u)
  +start = Nat.add(b,e)
  +mid = Nat.add(Nat.add(b,r),e)
  +next = Nat.add(p,plus)
  +end = Nat.add(Nat.mul(Nat.add(x,hi),u),e)
  +reach = Nat.add(p,Nat.add(Nat.mul(hi,u),e))
  +a = N.add_le_add_right(b,Nat.add(b,r),e,N.le_add_right(b,r))
  +f : N.le(mid,reach) = (%Equal.sym(Nat,mid,next,balance) : N.le(_,reach); N.add_le_add_left(plus,Nat.add(Nat.mul(hi,u),e),p,room))
  +all : N.le(start,end) = (%Equal.sym(Nat,end,reach,distribute(x,hi,u,e)) : N.le(start,_); N.le_trans(start,mid,reach,a,f))
  cancel(q,Nat.add(x,hi),u,e,pos,all)
