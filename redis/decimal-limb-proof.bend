import Base
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def upper(+w: U32,+width: U32) -> Nat:
  U32.to_nat(U32.shrn(w,U32.to_nat(width)))

def lower(+w: U32,+width: U32) -> Nat:
  U32.to_nat(U32.and(w,Bits.mask(width)))

def upper_div(+w: U32,+width: U32,+b: Nat,base: {L.pow2(U32.to_nat(width)) == b : Nat}) -> {upper(w,width) == Nat.div(U32.to_nat(w),b) : Nat}:
  %base : {upper(w,width) == Nat.div(U32.to_nat(w),_) : Nat}
  F.shrn_nat(w,U32.to_nat(width))

def lower_mod(+w: U32,+width: U32,+b: Nat,bits: N.le(U32.to_nat(width),32n),base: {L.pow2(U32.to_nat(width)) == b : Nat}) ->
    {lower(w,width) == Nat.mod(U32.to_nat(w),b) : Nat}:
  %base : {lower(w,width) == Nat.mod(U32.to_nat(w),_) : Nat}
  F.mask_mod(w,width,bits)

def split(+w: U32,+width: U32,+b: Nat,bits: N.le(U32.to_nat(width),32n),+base: {L.pow2(U32.to_nat(width)) == b : Nat}) ->
    {Nat.add(Nat.mul(upper(w,width),b),lower(w,width)) == U32.to_nat(w) : Nat}:
  %Equal.sym(Nat,upper(w,width),Nat.div(U32.to_nat(w),b),upper_div(w,width,b,base)) : {Nat.add(Nat.mul(_,b),lower(w,width)) == U32.to_nat(w) : Nat}
  %Equal.sym(Nat,lower(w,width),Nat.mod(U32.to_nat(w),b),lower_mod(w,width,b,bits,base)) : {Nat.add(Nat.mul(Nat.div(U32.to_nat(w),b),b),_) == U32.to_nat(w) : Nat}
  %N.mul_comm(b,Nat.div(U32.to_nat(w),b)) : {Nat.add(_,Nat.mod(U32.to_nat(w),b)) == U32.to_nat(w) : Nat}
  N.div_add_mod(U32.to_nat(w),b)

def mod_lt_pos(+x: Nat,b: Nat,positive: N.lt(0n,b)) -> N.lt(Nat.mod(x,b),b):
  match b:
    case 0n: Empty.absurd(N.lt(Nat.mod(x,0n),0n),N.lt_irrefl(0n)(positive))
    case 1n+p: N.mod_lt(x,p)

def lower_lt(+w: U32,+width: U32,+b: Nat,bits: N.le(U32.to_nat(width),32n),base: {L.pow2(U32.to_nat(width)) == b : Nat},positive: N.lt(0n,b)) -> N.lt(lower(w,width),b):
  %Equal.sym(Nat,lower(w,width),Nat.mod(U32.to_nat(w),b),lower_mod(w,width,b,bits,base)) : N.lt(_,b)
  mod_lt_pos(U32.to_nat(w),b,positive)

def upper_lt(+w: U32,+width: U32,+b: Nat,base: {L.pow2(U32.to_nat(width)) == b : Nat},room: {L.pow2(32n) == Nat.mul(b,b) : Nat}) -> N.lt(upper(w,width),b):
  %Equal.sym(Nat,upper(w,width),Nat.div(U32.to_nat(w),b),upper_div(w,width,b,base)) : N.lt(_,b)
  +n = U32.to_nat(w)
  +q = Nat.div(n,b)
  span : N.lt(n,Nat.mul(b,b)) = (%room : N.lt(n,_); L.u32_to_nat_lt(w))
  N.lt_of_mul_lt_mul_right(q,b,b,N.lt_of_le_of_lt(Nat.mul(q,b),n,Nat.mul(b,b),N.div_mul_le_self(n,b),span))
