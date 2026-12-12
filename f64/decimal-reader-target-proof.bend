import Base
import ./f64.bend as F
import ./decimal-reader-emit-proof.bend as Emit
import ./decimal-nearest-proof.bend as Near
import ./round-increment-proof.bend as Inc
import ./decimal-reader-repack-proof.bend as Bits
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import ./round-normal-proof.bend as Native
import ./round-adjust-add-proof.bend as Adjust
import ./round-remainder-proof.bend as Rem
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def low_flag(+a: U32,+b: U32,h: N.lt(U32.to_nat(a),U32.to_nat(b))) -> {U32.is_lt(a,b) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(a,b),Nat.is_lt(U32.to_nat(a),U32.to_nat(b)),L.u32_is_lt_nat(a,b)) : {_ == True{} : Bool}
  h

def no_ge(+a: U32,+b: U32,h: N.lt(U32.to_nat(a),U32.to_nat(b))) -> {U32.is_ge(a,b) == False{} : Bool}:
  Equal.trans(Bool,U32.is_ge(a,b),Bool.not(U32.is_lt(a,b)),False{},Near.ov_equiv(U32.cmp(a,b)),
    Equal.cong(Bool,Bool,Bool.not,U32.is_lt(a,b),True{},low_flag(a,b,h)))

def unpack_exp(+e: U32,+f: U32,+bias: U32,+rank: {U32.to_nat(e) == Nat.add(U32.to_nat(bias),U32.to_nat(f)) : Nat}) ->
    {U32.sub(e,bias) == f : U32}:
  +off = U32.to_nat(bias)
  +b = U32.to_nat(f)
  +p = Nat.add(off,b)
  +fit : N.le(off,U32.to_nat(e)) = (%Equal.sym(Nat,U32.to_nat(e),p,rank) : N.le(off,_); N.le_add_right(off,b))
  L.u32_to_nat_inj(U32.sub(e,bias),f,N.add_left_cancel(off,U32.to_nat(U32.sub(e,bias)),b,L.u32_sub_prefix(e,bias,p,fit,rank)))

def rank_bound(+base: Nat,+lim: Nat,+a: U32,+b: U32,word: {L.pow2(32n) == base : Nat},hi: N.lt(U32.to_nat(a),lim)) ->
    N.lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base)):
  +lo : N.lt(U32.to_nat(b),base) = (%word : N.lt(U32.to_nat(b),_); L.u32_to_nat_lt(b))
  Rem.rem_lt(base,U32.to_nat(a),U32.to_nat(b),lim,hi,lo)

def normal_at(+base: Nat,+lim: Nat,+e: U32,+h: U32,+l: U32,
    word: {L.pow2(32n) == base : Nat},limit: {L.pow2(21n) == lim : Nat},
    finite: N.lt(U32.to_nat(U.exp_word(h)),U32.to_nat(2047)),rank: {U32.to_nat(e) == Nat.add(4096n,U32.to_nat(U.exp_word(h))) : Nat},
    bounds: N.le(L.pow2(20n),U32.to_nat(U.sig_word(h))) & N.lt(U32.to_nat(U.sig_word(h)),L.pow2(21n))) ->
    {Near.carry_of(Bits.sign(h),e,F.W2{U.sig_word(h),l},Nat.is_lt(Inc.decode(base,F.W2{U.sig_word(h),l}),Nat.mul(lim,base))) == F.F64{h,l} : F.F64}:
  (+lo,hi) = bounds
  +a = U.sig_word(h)
  +ea = U.exp_word(h)
  +b = U32.sub(e,4096)
  +e_eq = unpack_exp(e,ea,4096,rank)
  +apos = N.lt_of_lt_of_le(0n,L.pow2(20n),U32.to_nat(a),W.pow2_pos(20n),lo)
  +room : N.lt(U32.to_nat(a),lim) = (%limit : N.lt(U32.to_nat(a),_); hi)
  +below : N.lt(U32.to_nat(b),U32.to_nat(2047)) = (%Equal.sym(U32,b,ea,e_eq) : N.lt(U32.to_nat(_),U32.to_nat(2047)); finite)
  Emit.normal(base,lim,e,h,l,rank_bound(base,lim,a,l,word,room),Native.nonzero(a,apos),
    Native.ge_cut(a,1048576,L.pow2(20n),Adjust.one_significand(),lo),no_ge(b,2047,below),e_eq)

def normal(+base: Nat,+lim: Nat,+e: U32,+h: U32,+l: U32,
    word: {L.pow2(32n) == base : Nat},limit: {L.pow2(21n) == lim : Nat},
    finite: N.lt(U32.to_nat(U.exp_word(h)),U32.to_nat(2047)),rank: {U32.to_nat(e) == Nat.add(4096n,U32.to_nat(U.exp_word(h))) : Nat}) ->
    {Near.carry_of(Bits.sign(h),e,F.W2{U.sig_word(h),l},Nat.is_lt(Inc.decode(base,F.W2{U.sig_word(h),l}),Nat.mul(lim,base))) == F.F64{h,l} : F.F64}:
  normal_at(base,lim,e,h,l,word,limit,finite,rank,Sig.sig_range(h))

def full_word(+base: Nat,+a: U32,+lim: Nat,rank: {U32.to_nat(a) == lim : Nat}) -> {Inc.decode(base,F.W2{a,0}) == Nat.mul(lim,base) : Nat}:
  +v = U32.to_nat(a)
  +x = Nat.mul(v,base)
  Equal.trans(Nat,Nat.add(x,0n),x,Nat.mul(lim,base),N.add_zero(x),Equal.cong(Nat,Nat,z => Nat.mul(z,base),v,lim,rank))

def hidden_only(+h: U32,frac: {Sig.fraction(h) == 0 : U32}) -> {U.sig_word(h) == 1048576 : U32}:
  %Equal.sym(U32,Sig.fraction(h),0,frac) : {U32.or(_,1048576) == 1048576 : U32}
  {==}

def carry(+base: Nat,+lim: Nat,+e: U32,+h: U32,+a: U32,
    lim_word: {U32.to_nat(a) == lim : Nat},frac: {Sig.fraction(h) == 0 : U32},
    finite: N.lt(U32.to_nat(U.exp_word(h)),U32.to_nat(2047)),
    rank: {U32.to_nat(U32.add(e,1)) == Nat.add(4096n,U32.to_nat(U.exp_word(h))) : Nat}) ->
    {Near.carry_of(Bits.sign(h),e,F.W2{a,0},Nat.is_lt(Inc.decode(base,F.W2{a,0}),Nat.mul(lim,base))) == F.F64{h,0} : F.F64}:
  +s = Bits.sign(h)
  +r = Inc.decode(base,F.W2{a,0})
  +limb = Nat.mul(lim,base)
  +x = U32.sub(U32.add(e,1),4096)
  +exp = U.exp_word(h)
  +exp_eq = unpack_exp(U32.add(e,1),exp,4096,rank)
  +test : {Nat.is_lt(r,limb) == False{} : Bool} = (
    %Equal.sym(Nat,r,limb,full_word(base,a,lim,lim_word)) : {Nat.is_lt(_,limb) == False{} : Bool}; N.not_lt_of_le(limb,limb,N.le_refl(limb)))
  +ok : N.lt(U32.to_nat(x),U32.to_nat(2047)) = (%Equal.sym(U32,x,exp,exp_eq) : N.lt(U32.to_nat(_),U32.to_nat(2047)); finite)
  +target : F.F64 = F.F64{h,0}
  Equal.trans(F.F64,Near.carry_of(s,e,F.W2{a,0},Nat.is_lt(r,limb)),F.F64.pack(s,x,1048576,0),target,
    Emit.carried(base,lim,s,e,a,0,test,no_ge(x,2047,ok)),
    (%Equal.sym(U32,x,exp,exp_eq) : {F.F64.pack(s,_,1048576,0) == target : F.F64};
     %hidden_only(h,frac) : {F.F64.pack(s,exp,_,0) == target : F.F64}; Bits.normal(h,0)))
