import Base
import ./round-normal-proof.bend as P
import ./round-increment-proof.bend as U
import ./trunc-proof.bend as T
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def room(+n: Nat, h: N.lt(n,8192n)) -> N.lt(n,L.pow2(32n)):
  N.lt_trans(n,8192n,L.pow2(32n),h,W.pow2_lt(13n,32n,{==}))

def amount(+n: Nat, +extra: Nat, h: N.lt(n,1075n), hb: N.le(extra,4097n)) -> N.lt(Nat.add(n,extra),8192n):
  N.lt_of_lt_of_le(Nat.add(n,extra),Nat.add(1075n,extra),8192n,N.add_lt_add_right(n,1075n,extra,h),
    N.le_trans(Nat.add(1075n,extra),5172n,8192n,N.add_le_add_left(extra,4097n,1075n,hb),{==}))

def exact_add(+a: U32, +b: U32, +n: Nat, +eq: {U32.to_nat(b) == n : Nat},
    h: N.lt(Nat.add(U32.to_nat(a),n),L.pow2(32n))) -> {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),n) : Nat}:
  %eq : {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),_) : Nat}
  L.u32_add_nat(a,b,(%Equal.sym(Nat,U32.to_nat(b),n,eq) : N.lt(Nat.add(U32.to_nat(a),_),L.pow2(32n)); h))

def biased(+e: U32, h: N.lt(U32.to_nat(e),1075n)) -> {U32.to_nat(U32.add(e,4096)) == Nat.add(U32.to_nat(e),4096n) : Nat}:
  exact_add(e,4096,4096n,{==},room(Nat.add(U32.to_nat(e),4096n),amount(U32.to_nat(e),4096n,h,{==})))

def bias_le(+n: Nat, +b: Nat, e: {b == Nat.add(n,4096n) : Nat}, h: N.le(1023n,n)) -> N.le(5119n,b):
  %Equal.sym(Nat,b,Nat.add(n,4096n),e) : N.le(5119n,_)
  N.add_le_add_right(1023n,n,4096n,h)

def bias_after_unit(+e: U32, h: N.le(1023n,U32.to_nat(e)), lt: N.lt(U32.to_nat(e),1075n)) -> {U32.is_lt(U32.add(e,4096),5119) == False{} : Bool}:
  +w = U32.add(e,4096)
  P.ge_cut(w,5119,5119n,{==},bias_le(U32.to_nat(e),U32.to_nat(w),biased(e,lt),h))

def offset_of(+b: Nat, +n: Nat, eq: {b == Nat.add(n,4096n) : Nat}) -> {Nat.sub(b,5119n) == Nat.sub(n,1023n) : Nat}:
  %Equal.sym(Nat,b,Nat.add(n,4096n),eq) : {Nat.sub(_,5119n) == Nat.sub(n,1023n) : Nat}
  %Equal.sym(Nat,5119n,Nat.add(4096n,1023n),{==}) : {Nat.sub(Nat.add(n,4096n),_) == Nat.sub(n,1023n) : Nat}
  %Equal.sym(Nat,Nat.add(n,4096n),Nat.add(4096n,n),N.add_comm(n,4096n)) : {Nat.sub(_,Nat.add(4096n,1023n)) == Nat.sub(n,1023n) : Nat}
  N.add_sub_add_left(4096n,n,1023n)

def offset(+e: U32, h: N.le(1023n,U32.to_nat(e)), +lt: N.lt(U32.to_nat(e),1075n)) ->
    {U32.to_nat(U32.sub(U32.add(e,4096),5119)) == Nat.sub(U32.to_nat(e),1023n) : Nat}:
  +w = U32.add(e,4096)
  +n = U32.to_nat(e)
  +b = U32.to_nat(w)
  +eq = biased(e,lt)
  Equal.trans(Nat,U32.to_nat(U32.sub(w,5119)),Nat.sub(b,5119n),Nat.sub(n,1023n),L.u32_sub_nat(w,5119,bias_le(n,b,eq,h)),offset_of(b,n,eq))

def debias_value(+b: Nat, +n: Nat, eq: {b == Nat.add(n,4096n) : Nat}) -> {Nat.sub(b,4096n) == n : Nat}:
  %Equal.sym(Nat,b,Nat.add(n,4096n),eq) : {Nat.sub(_,4096n) == n : Nat}
  N.add_sub_cancel(n,4096n)

def enough(+b: Nat, +n: Nat, eq: {b == Nat.add(n,4096n) : Nat}) -> N.le(4096n,b):
  %Equal.sym(Nat,b,Nat.add(n,4096n),eq) : N.le(4096n,_)
  N.le_add_left(4096n,n)

def debias(+e: U32, h: N.lt(U32.to_nat(e),1075n)) -> {U32.sub(U32.add(e,4096),4096) == e : U32}:
  +w = U32.add(e,4096)
  +eq = biased(e,h)
  L.u32_to_nat_inj(U32.sub(w,4096),e,Equal.trans(Nat,U32.to_nat(U32.sub(w,4096)),Nat.sub(U32.to_nat(w),4096n),U32.to_nat(e),
    L.u32_sub_nat(w,4096,enough(U32.to_nat(w),U32.to_nat(e),eq)),debias_value(U32.to_nat(w),U32.to_nat(e),eq)))

def succ_room(+n: Nat, h: N.lt(n,8192n)) -> N.lt(1n+n,L.pow2(32n)):
  N.lt_of_le_of_lt(1n+n,8192n,L.pow2(32n),N.succ_le_of_lt(n,8192n,h),W.pow2_lt(13n,32n,{==}))

def shifted_room(+n: Nat, +b: Nat, e: {b == Nat.add(n,4096n) : Nat}, h: N.lt(n,1075n)) -> N.lt(b,8192n):
  L.lt_rw(b,Nat.add(n,4096n),8192n,e,amount(n,4096n,h,{==}))

def inc_exact(+w: U32, h: N.lt(1n+U32.to_nat(w),L.pow2(32n))) -> {U32.to_nat(U32.add(w,1)) == 1n+U32.to_nat(w) : Nat}:
  %Equal.sym(U32,U32.add(w,1),U32.inc(w),U.add_one(w)) : {U32.to_nat(_) == 1n+U32.to_nat(w) : Nat}
  L.u32_inc_nat(w,h)

def bump_nat(+e: U32, +h: N.lt(U32.to_nat(e),1075n)) ->
    {U32.to_nat(U32.add(U32.add(e,4096),1)) == Nat.add(1n+U32.to_nat(e),4096n) : Nat}:
  +n = U32.to_nat(e)
  +w = U32.add(e,4096)
  +b = U32.to_nat(w)
  +eq = biased(e,h)
  +sb = succ_room(b,shifted_room(n,b,eq,h))
  Equal.trans(Nat,U32.to_nat(U32.add(w,1)),1n+b,Nat.add(1n+n,4096n),inc_exact(w,sb),
    Equal.cong(Nat,Nat,z => 1n+z,b,Nat.add(n,4096n),eq))

def debias_bump(+e: U32, +h: N.lt(U32.to_nat(e),1075n)) ->
    {U32.to_nat(U32.sub(U32.add(U32.add(e,4096),1),4096)) == 1n+U32.to_nat(e) : Nat}:
  +b = U32.add(U32.add(e,4096),1)
  +n : Nat = 1n+U32.to_nat(e)
  +eq = bump_nat(e,h)
  Equal.trans(Nat,U32.to_nat(U32.sub(b,4096)),Nat.sub(U32.to_nat(b),4096n),n,
    L.u32_sub_nat(b,4096,enough(U32.to_nat(b),n,eq)),debias_value(U32.to_nat(b),n,eq))

def cutoff(+n: Nat, h: N.le(1023n,n)) -> {Nat.sub(52n,Nat.sub(n,1023n)) == Nat.sub(1075n,n) : Nat}:
  +d = Nat.sub(n,1023n)
  +s = Nat.add(1023n,d)
  +sn = Equal.trans(Nat,s,Nat.add(d,1023n),n,N.add_comm(1023n,d),N.sub_add_cancel(n,1023n,h))
  Equal.trans(Nat,Nat.sub(52n,d),Nat.sub(1075n,s),Nat.sub(1075n,n),N.sub_sub(1075n,1023n,d),
    Equal.cong(Nat,Nat,z => Nat.sub(1075n,z),s,n,sn))

def offset_room_at(+n: Nat, +w: Nat, eq: {w == Nat.sub(n,1023n) : Nat}, h: N.lt(n,1075n)) -> N.lt(w,53n):
  %Equal.sym(Nat,w,Nat.sub(n,1023n),eq) : N.lt(_,53n)
  N.lt_of_le_of_lt(Nat.sub(n,1023n),52n,53n,N.sub_le_sub_right(n,1075n,N.le_of_lt(n,1075n,h),1023n),{==})

def offset_room(+e: U32, lo: N.le(1023n,U32.to_nat(e)), +hi: N.lt(U32.to_nat(e),1075n)) ->
    N.lt(U32.to_nat(U32.sub(U32.add(e,4096),5119)),53n):
  +n = U32.to_nat(e)
  +w = U32.sub(U32.add(e,4096),5119)
  offset_room_at(n,U32.to_nat(w),offset(e,lo,hi),hi)

def neq_from_lt(a: Nat, b: Nat, h: N.lt(a,b)) -> {Nat.is_eq(a,b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({True{} == False{} : Bool},T.false_true(h))
    case 0n 1n+p:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      neq_from_lt(p,q,h)

def eq_false(+x: U32, +y: U32, h: N.lt(U32.to_nat(x),U32.to_nat(y))) -> {U32.is_eq(x,y) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_eq(x,y),Nat.is_eq(U32.to_nat(x),U32.to_nat(y)),L.u32_is_eq_nat(x,y)) : {_ == False{} : Bool}
  neq_from_lt(U32.to_nat(x),U32.to_nat(y),h)

def lower_zero(+x: U32, h: N.le(1023n,U32.to_nat(x))) -> {U32.is_zero(x) == False{} : Bool}:
  P.nonzero(x,N.lt_of_lt_of_le(0n,1023n,U32.to_nat(x),{==},h))

def below_inf(+x: U32, h: N.lt(U32.to_nat(x),1075n)) -> {U32.is_eq(x,2047) == False{} : Bool}:
  eq_false(x,2047,N.lt_trans(U32.to_nat(x),1075n,2047n,h,{==}))

def exp_room(+n: Nat, h: N.lt(n,1076n)) -> N.lt(n,L.pow2(11n)):
  N.lt_trans(n,1076n,L.pow2(11n),h,{==})

def lt_ge_false(c: Cmp, e: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd({True{} == False{} : Bool},T.false_true(e))
    case GT{}: Empty.absurd({True{} == False{} : Bool},T.false_true(e))

def finite(+e: U32, h: N.lt(U32.to_nat(e),1076n)) -> {U32.is_ge(e,2047) == False{} : Bool}:
  +l : {U32.is_lt(e,2047) == True{} : Bool} =
    (%Equal.sym(Bool,U32.is_lt(e,2047),Nat.is_lt(U32.to_nat(e),U32.to_nat(2047)),L.u32_is_lt_nat(e,2047)) : {_ == True{} : Bool};
      N.lt_trans(U32.to_nat(e),1076n,2047n,h,{==}))
  lt_ge_false(U32.cmp(e,2047),l)

def bumped_room(+e: U32, +h: N.lt(U32.to_nat(e),1075n)) -> N.lt(U32.to_nat(U32.sub(U32.add(U32.add(e,4096),1),4096)),1076n):
  +v = U32.to_nat(U32.sub(U32.add(U32.add(e,4096),1),4096))
  L.lt_rw(v,1n+U32.to_nat(e),1076n,debias_bump(e,h),h)
