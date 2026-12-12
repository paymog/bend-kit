import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bounded_room(+exp: U32,+high: N.le(4097n,U32.to_nat(exp))) ->
    {Nat.add(U32.to_nat(U32.sub(exp,4097)),4097n) == U32.to_nat(exp) : Nat}:
  %Equal.sym(Nat,U32.to_nat(U32.sub(exp,4097)),Nat.sub(U32.to_nat(exp),4097n),L.u32_sub_nat(exp,4097,high)) :
    {Nat.add(_,4097n) == U32.to_nat(exp) : Nat}
  N.sub_add_cancel(U32.to_nat(exp),4097n,high)

def Fits(+exp: U32,+need: U32,adjusted: U32) -> Type:
  N.le(4097n,U32.to_nat(adjusted)) & {Nat.add(U32.to_nat(adjusted),U32.to_nat(need)) == U32.to_nat(exp) : Nat}

def internal(+e: Nat,+bias: Nat,+need: Nat,+room: Nat,+split: {Nat.add(bias,room) == e : Nat},
    +enough: N.le(need,room)) -> N.le(bias,Nat.sub(e,need)) & {Nat.add(Nat.sub(e,need),need) == e : Nat}:
  +room_le : N.le(room,e) = (%split : N.le(room,_); N.le_add_left(room,bias))
  +need_le = N.le_trans(need,room,e,enough,room_le)
  +base : {Nat.sub(e,room) == bias : Nat} = (%split : {Nat.sub(_,room) == bias : Nat}; N.add_sub_cancel(bias,room))
  ((%base : N.le(_,Nat.sub(e,need)); N.sub_le_sub_left(need,room,enough,e)),N.sub_add_cancel(e,need,need_le))

def fitted_at(+exp: U32,+need: U32,+room: Nat,+split: {Nat.add(4097n,room) == U32.to_nat(exp) : Nat},+enough: N.le(U32.to_nat(need),room)) ->
    Fits(exp,need,U32.sub(exp,need)):
  +e = U32.to_nat(exp)
  +k = U32.to_nat(need)
  +room_le : N.le(room,e) = (%split : N.le(room,_); N.le_add_left(room,4097n))
  +need_le = N.le_trans(k,room,e,enough,room_le)
  %Equal.sym(Nat,U32.to_nat(U32.sub(exp,need)),Nat.sub(e,k),L.u32_sub_nat(exp,need,need_le)) :
    N.le(4097n,_) & {Nat.add(_,k) == e : Nat}
  internal(e,4097n,k,room,split,enough)

def fitted(+exp: U32,+need: U32,high: N.le(4097n,U32.to_nat(exp)),fit: {U32.is_le(need,U32.sub(exp,4097)) == True{} : Bool}) ->
    Fits(exp,need,U32.sub(exp,need)):
  +room = U32.to_nat(U32.sub(exp,4097))
  +sum = Equal.trans(Nat,Nat.add(4097n,room),Nat.add(room,4097n),U32.to_nat(exp),N.add_comm(4097n,room),bounded_room(exp,high))
  fitted_at(exp,need,room,sum,(%L.u32_is_le_nat(need,U32.sub(exp,4097)) : {_ == True{} : Bool}; fit))

def limited(+exp: U32,high: N.le(4097n,U32.to_nat(exp))) -> Fits(exp,U32.sub(exp,4097),4097):
  +room = U32.to_nat(U32.sub(exp,4097))
  ({==},Equal.trans(Nat,Nat.add(4097n,room),Nat.add(room,4097n),U32.to_nat(exp),N.add_comm(4097n,room),bounded_room(exp,high)))
