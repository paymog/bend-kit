import Base
import ./f64.bend as F
import ./decimal-left-bits-proof.bend as Left
import ./decimal-right-bits-proof.bend as Right
import ./decimal-quotient-word-proof.bend as W
import ./decimal-restoring-proof.bend as Restore
import ./decimal-nearest-proof.bend as Near
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word_lt(+k: U32,+cut: U32,+n: Nat,eq: {U32.to_nat(cut) == n : Nat},within: N.lt(U32.to_nat(k),n)) ->
    {U32.is_lt(k,cut) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(k,cut),Nat.is_lt(U32.to_nat(k),U32.to_nat(cut)),L.u32_is_lt_nat(k,cut)) : {_ == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(cut),n,eq) : {Nat.is_lt(U32.to_nat(k),_) == True{} : Bool}
  within

def word_not_ge(+k: U32,+cut: U32,lt: {U32.is_lt(k,cut) == True{} : Bool}) -> {U32.is_ge(k,cut) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_ge(k,cut),Bool.not(U32.is_lt(k,cut)),Near.ov_equiv(U32.cmp(k,cut))) : {_ == False{} : Bool}
  %Equal.sym(Bool,U32.is_lt(k,cut),True{},lt) : {Bool.not(_) == False{} : Bool}
  {==}

def small_mask(+k: U32,fit: N.lt(U32.to_nat(k),32n)) -> {U32.and(k,31) == k : U32}:
  Field.and_mask_small(k,5,{==},fit)

def small_limb(+k: U32,fit: N.lt(U32.to_nat(k),32n)) -> {U32.to_nat(U32.shrn(k,5n)) == 0n : Nat}:
  Equal.trans(Nat,U32.to_nat(U32.shrn(k,5n)),Nat.div(U32.to_nat(k),32n),0n,Field.shrn_nat(k,5n),
    N.div_eq_zero_of_le(U32.to_nat(k),31n,N.le_of_lt_succ(U32.to_nat(k),31n,fit)))

def small_right(+k: U32,+w: F.W4,+fit: N.lt(U32.to_nat(k),32n)) -> {F.W4.shr(w,k) == F.W4.shr.bits(k,w,False{}) : F.W4 & Bool}:
  +lo = U32.to_nat(k)
  +wide = word_not_ge(k,128,word_lt(k,128,128n,{==},N.lt_trans(lo,32n,128n,fit,{==})))
  %Equal.sym(Bool,U32.is_ge(k,128),False{},wide) : {F.W4.shr.wide(_,k,w) == F.W4.shr.bits(k,w,False{}) : F.W4 & Bool}
  %Equal.sym(Nat,U32.to_nat(U32.shrn(k,5n)),0n,small_limb(k,fit)) :
    {F.W4.shr.limbs(_,U32.and(k,31),w) == F.W4.shr.bits(k,w,False{}) : F.W4 & Bool}
  %Equal.sym(U32,U32.and(k,31),k,small_mask(k,fit)) : {F.W4.shr.bits(_,w,False{}) == F.W4.shr.bits(k,w,False{}) : F.W4 & Bool}
  {==}

def small_left(+k: U32,+w: F.W4,+fit: N.lt(U32.to_nat(k),32n)) -> {F.W4.shl(w,k) == F.W4.shl.bits(k,w) : F.W4}:
  +lo = U32.to_nat(k)
  +wide = word_not_ge(k,128,word_lt(k,128,128n,{==},N.lt_trans(lo,32n,128n,fit,{==})))
  %Equal.sym(Bool,U32.is_ge(k,128),False{},wide) : {F.W4.shl.wide(_,k,w) == F.W4.shl.bits(k,w) : F.W4}
  %Equal.sym(Nat,U32.to_nat(U32.shrn(k,5n)),0n,small_limb(k,fit)) : {F.W4.shl.limbs(_,U32.and(k,31),w) == F.W4.shl.bits(k,w) : F.W4}
  %Equal.sym(U32,U32.and(k,31),k,small_mask(k,fit)) : {F.W4.shl.bits(_,w) == F.W4.shl.bits(k,w) : F.W4}
  {==}

def complement(+k: U32,fit: N.lt(U32.to_nat(k),32n)) -> {Nat.add(U32.to_nat(U32.sub(32,k)),U32.to_nat(k)) == 32n : Nat}:
  +n = U32.to_nat(k)
  +le = N.le_of_lt(n,32n,fit)
  %Equal.sym(Nat,U32.to_nat(U32.sub(32,k)),Nat.sub(32n,n),L.u32_sub_nat(32,k,le)) : {Nat.add(_,n) == 32n : Nat}
  N.sub_add_cancel(32n,n,le)

def nonzero_right(+k: U32,+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    +fit: N.lt(U32.to_nat(k),32n),nz: {U32.is_zero(k) == False{} : Bool},word: {L.pow2(32n) == base : Nat}) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),L.pow2(U32.to_nat(k)),F.W4.shr(F.W4{a,b,c,d},k)):
  +w : F.W4 = F.W4{a,b,c,d}
  +n = U32.to_nat(k)
  +j = U32.to_nat(U32.sub(32,k))
  +target = W.rank(w,base)
  %Equal.sym(F.W4 & Bool,F.W4.shr(w,k),F.W4.shr.bits(k,w,False{}),small_right(k,w,fit)) : Restore.Restored(base,target,L.pow2(n),_)
  %Equal.sym(Bool,U32.is_zero(k),False{},nz) : Restore.Restored(base,target,L.pow2(n),F.W4.shr.bits.z(_,k,w,False{}))
  Right.actual(k,j,base,a,b,c,d,complement(k,fit),word)

def nonzero_left(+k: U32,+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    +fit: N.lt(U32.to_nat(k),32n),nz: {U32.is_zero(k) == False{} : Bool},word: {L.pow2(32n) == base : Nat},
    room: {Field.high(32n,U32.to_nat(U32.sub(32,k)),Field.word(a)) == 0n : Nat}) ->
    {W.rank(F.W4.shl(F.W4{a,b,c,d},k),base) == Nat.mul(W.rank(F.W4{a,b,c,d},base),L.pow2(U32.to_nat(k))) : Nat}:
  +w : F.W4 = F.W4{a,b,c,d}
  +n = U32.to_nat(k)
  +j = U32.to_nat(U32.sub(32,k))
  +sum = Equal.trans(Nat,Nat.add(n,j),Nat.add(j,n),32n,N.add_comm(n,j),complement(k,fit))
  +factor : {Nat.mul(L.pow2(n),L.pow2(j)) == base : Nat} =
    (%Field.pow2_add(n,j) : {_ == base : Nat}
     %Equal.sym(Nat,Nat.add(n,j),32n,sum) : {L.pow2(_) == base : Nat}
     word)
  +target = Nat.mul(W.rank(w,base),L.pow2(n))
  %Equal.sym(F.W4,F.W4.shl(w,k),F.W4.shl.bits(k,w),small_left(k,w,fit)) : {W.rank(_,base) == target : Nat}
  %Equal.sym(Bool,U32.is_zero(k),False{},nz) : {W.rank(F.W4.shl.bits.z(_,k,w),base) == target : Nat}
  Left.actual(n,j,base,a,b,c,d,sum,factor,room)
