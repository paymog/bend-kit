import Base
import ./f64.bend as F
import ./limb-add-proof.bend as A
import ./round-increment-proof.bend as I
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def low_carry(l: F.Limb) -> U32:
  match l:
    case F.Limb{s,c}:
      c

def bit_bound(q: Bool) -> N.le(U32.to_nat(F.u01(q)),1n):
  match q:
    case False{}:
      {==}
    case True{}:
      {==}

def carry_bound(+a: U32, +b: U32, +c: U32) -> N.le(U32.to_nat(low_carry(F.Limb.add(a,b,c))),1n):
  +s = U32.add(a,b)
  bit_bound(Bool.or(U32.is_lt(s,a),U32.is_lt(U32.add(s,c),s)))

def digit(l: F.Limb) -> Nat:
  match l:
    case F.Limb{s,c}:
      U32.to_nat(s)

def small_digit(+q: Bool, +m: Nat, +s: U32, +v: Nat,
    h: N.lt(v,m), e: {A.decoded(m,F.Limb{s,F.u01(q)}) == v : Nat}) -> {U32.to_nat(s) == v : Nat}:
  L.add_no_carry(q,U32.to_nat(s),m,v,
    (%A.scale_carry(q,m) : {Nat.add(U32.to_nat(s),_) == v : Nat}; e),h)

def no_wrap(+m: Nat, +a: U32, +b: U32, +c: U32,
    h: N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)),m),
    e: {A.decoded(m,F.Limb.add(a,b,c)) == Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)) : Nat}) ->
    {digit(F.Limb.add(a,b,c)) == Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)) : Nat}:
  +r = U32.add(a,b)
  +s = U32.add(r,c)
  small_digit(Bool.or(U32.is_lt(r,a),U32.is_lt(s,r)),m,s,Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)),h,e)

def upper_value(m: Nat, w: F.W4) -> Nat:
  match w:
    case F.W4{a,b,c,d}:
      I.decode(m,F.W2{a,b})

def cross(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
    {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),Nat.add(c,d)),Nat.add(a,Nat.add(b,Nat.add(c,d))),N.add_assoc(a,b,Nat.add(c,d))) : {_ == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  %N.add_assoc(b,c,d) : {Nat.add(a,_) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  %Equal.sym(Nat,Nat.add(b,c),Nat.add(c,b),N.add_comm(b,c)) : {Nat.add(a,Nat.add(_,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(c,b),d),Nat.add(c,Nat.add(b,d)),N.add_assoc(c,b,d)) : {Nat.add(a,_) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(a,c),Nat.add(b,d)),Nat.add(a,Nat.add(c,Nat.add(b,d))),N.add_assoc(a,c,Nat.add(b,d)))

def wide_digits(+m: Nat, +a: Nat, +x: Nat, +b: Nat, +y: Nat, +hi: Nat, +lo: Nat, +c: Nat,
    hi_eq: {hi == Nat.add(Nat.add(a,b),c) : Nat}, lo_eq: {Nat.add(lo,Nat.mul(c,m)) == Nat.add(x,y) : Nat}) ->
    {Nat.add(Nat.mul(hi,m),lo) == Nat.add(Nat.add(Nat.mul(a,m),x),Nat.add(Nat.mul(b,m),y)) : Nat}:
  +upper = Nat.mul(Nat.add(a,b),m)
  +carry = Nat.mul(c,m)
  +goal = Nat.add(Nat.add(Nat.mul(a,m),x),Nat.add(Nat.mul(b,m),y))
  %Equal.sym(Nat,hi,Nat.add(Nat.add(a,b),c),hi_eq) : {Nat.add(Nat.mul(_,m),lo) == goal : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(Nat.add(a,b),c),m),Nat.add(upper,carry),N.add_mul(Nat.add(a,b),c,m)) : {Nat.add(_,lo) == goal : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(upper,carry),lo),Nat.add(Nat.add(upper,lo),carry),A.add_swap(upper,carry,lo)) : {_ == goal : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(upper,lo),carry),Nat.add(upper,Nat.add(lo,carry)),N.add_assoc(upper,lo,carry)) : {_ == goal : Nat}
  %Equal.sym(Nat,Nat.add(lo,carry),Nat.add(x,y),lo_eq) : {Nat.add(upper,_) == goal : Nat}
  %Equal.sym(Nat,upper,Nat.add(Nat.mul(a,m),Nat.mul(b,m)),N.add_mul(a,b,m)) : {Nat.add(_,Nat.add(x,y)) == goal : Nat}
  cross(Nat.mul(a,m),Nat.mul(b,m),x,y)

def finish(+m: Nat, +lo: U32, h: F.Limb) ->
    {upper_value(m,F.W4.add.a(0,0,lo,h)) == Nat.add(Nat.mul(digit(h),m),U32.to_nat(lo)) : Nat}:
  match h:
    case F.Limb{hi,c}:
      {==}

def unpack_low(+m: Nat, +a: U32, +x: U32, +b: U32, +y: U32, l: F.Limb,
    e: {A.decoded(m,l) == Nat.add(U32.to_nat(x),U32.to_nat(y)) : Nat},
    d: {digit(F.Limb.add(a,b,low_carry(l))) == Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(low_carry(l))) : Nat}) ->
    {upper_value(m,F.W4.add.b(a,b,0,0,l)) == Nat.add(I.decode(m,F.W2{a,x}),I.decode(m,F.W2{b,y})) : Nat}:
  match l:
    case F.Limb{+lo,+c}:
      +h = F.Limb.add(a,b,c)
      %Equal.sym(Nat,upper_value(m,F.W4.add.a(0,0,lo,h)),Nat.add(Nat.mul(digit(h),m),U32.to_nat(lo)),finish(m,lo,h)) :
        {_ == Nat.add(I.decode(m,F.W2{a,x}),I.decode(m,F.W2{b,y})) : Nat}
      wide_digits(m,U32.to_nat(a),U32.to_nat(x),U32.to_nat(b),U32.to_nat(y),digit(h),U32.to_nat(lo),U32.to_nat(c),d,e)

def upper_room(+a: U32, +b: U32, +c: U32, +m: Nat, b1: N.le(U32.to_nat(c),1n),
    room: N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),1n),m)) ->
    N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)),m):
  +s = Nat.add(U32.to_nat(a),U32.to_nat(b))
  N.lt_of_le_of_lt(Nat.add(s,U32.to_nat(c)),Nat.add(s,1n),m,N.add_le_add_left(U32.to_nat(c),1n,s,b1),room)

def lower_zero(+m: Nat, +x: U32, +y: U32,
    e: {A.decoded(m,F.Limb.add(x,y,0)) == Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(0)) : Nat}) ->
    {A.decoded(m,F.Limb.add(x,y,0)) == Nat.add(U32.to_nat(x),U32.to_nat(y)) : Nat}:
  +s = Nat.add(U32.to_nat(x),U32.to_nat(y))
  Equal.trans(Nat,A.decoded(m,F.Limb.add(x,y,0)),Nat.add(s,U32.to_nat(0)),s,e,N.add_zero(s))

def exact_at(+m: Nat, +a: U32, +x: U32, +b: U32, +y: U32, room: N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),1n),m),
    lo: {A.decoded(m,F.Limb.add(x,y,0)) == Nat.add(U32.to_nat(x),U32.to_nat(y)) : Nat},
    hi: {A.decoded(m,F.Limb.add(a,b,low_carry(F.Limb.add(x,y,0)))) ==
      Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(low_carry(F.Limb.add(x,y,0)))) : Nat}) ->
    {upper_value(m,F.W4.add(F.W4{a,x,0,0},F.W4{b,y,0,0})) == Nat.add(I.decode(m,F.W2{a,x}),I.decode(m,F.W2{b,y})) : Nat}:
  +l = F.Limb.add(x,y,0)
  +c = low_carry(l)
  unpack_low(m,a,x,b,y,l,lo,no_wrap(m,a,b,c,upper_room(a,b,c,m,carry_bound(x,y,0),room),hi))

def low_exact(+x: U32, +y: U32) -> {A.decoded(L.pow2(32n),F.Limb.add(x,y,0)) == Nat.add(U32.to_nat(x),U32.to_nat(y)) : Nat}:
  lower_zero(L.pow2(32n),x,y,A.exact(x,y,0,{==}))

def exact(+a: U32, +x: U32, +b: U32, +y: U32, room: N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),1n),L.pow2(32n))) ->
    {upper_value(L.pow2(32n),F.W4.add(F.W4{a,x,0,0},F.W4{b,y,0,0})) == Nat.add(I.decode(L.pow2(32n),F.W2{a,x}),I.decode(L.pow2(32n),F.W2{b,y})) : Nat}:
  +c = low_carry(F.Limb.add(x,y,0))
  exact_at(L.pow2(32n),a,x,b,y,room,low_exact(x,y),A.exact(a,b,c,carry_bound(x,y,0)))

def high(w: F.W4) -> U32:
  match w:
    case F.W4{a,b,c,d}: a

def low(w: F.W4) -> U32:
  match w:
    case F.W4{a,b,c,d}: b

def Retained(+w: F.W4) -> Data:
  {w == F.W4{high(w),low(w),0,0} : F.W4}

def high_only(l: F.Limb, b: U32) -> Retained(F.W4.add.a(0,0,b,l)):
  match l:
    case F.Limb{a,c}: {==}

def compose_only(+a: U32, +b: U32, l: F.Limb) -> Retained(F.W4.add.b(a,b,0,0,l)):
  match l:
    case F.Limb{x,c}:
      high_only(F.Limb.add(a,b,c),x)

def retained(+a: U32, +x: U32, +b: U32, +y: U32) -> Retained(F.W4.add(F.W4{a,x,0,0},F.W4{b,y,0,0})):
  compose_only(a,b,F.Limb.add(x,y,0))
