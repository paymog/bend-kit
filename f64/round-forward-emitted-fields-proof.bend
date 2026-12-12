import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-pack-bits-proof.bend as Bits
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-pack-proof.bend as Pack
import ./mul-operand-proof.bend as Operand
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-nearest-proof.bend as W
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import ./decimal-reader-repack-proof.bend as Repack
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exp_not_cut(+e: U32,+cut: U32,same: Bool,+lt: N.lt(U32.to_nat(e),U32.to_nat(cut)),test: {U32.is_eq(e,cut) == same : Bool}) -> {U32.is_eq(e,cut) == False{} : Bool}:
  match same:
    case False{}: test
    case True{}:
      +a = U32.to_nat(e)
      +b = U32.to_nat(cut)
      +eq = N.eq_of_is_eq(a,b,(%L.u32_is_eq_nat(e,cut) : {_ == True{} : Bool}; test))
      Empty.absurd({U32.is_eq(e,cut) == False{} : Bool},N.lt_irrefl(a)((%Equal.sym(Nat,a,b,eq) : N.lt(a,_); lt)))

def positive_exp(+e: U32,pos: N.lt(0n,U32.to_nat(e))) -> {U32.is_lt(e,1) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(e,1),Nat.is_lt(U32.to_nat(e),1n),L.u32_is_lt_nat(e,1)) : {_ == False{} : Bool}
  N.not_lt_of_le(1n,U32.to_nat(e),N.succ_le_of_lt(0n,U32.to_nat(e),pos))

type Decoded<-base: Nat,-s: Bool,-e: U32,-a: U32,-b: U32,-be: U32> is Data:
  Decoded{sgn: {Repack.sign(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == F.u01(s) : U32},
    finite: {M.exponent_all(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == False{} : Bool},
    nonzero: {Packed.zero(F.F64.hi(F.F64.pack(F.u01(s),e,a,b)),b) == False{} : Bool},
    biased: {Fields.biased(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == be : U32},
    coeff: {Fields.high(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == a : U32}}

def biased_at(+h: U32,+e: U32,+t: Bool,exp: {Fields.exponent(h) == e : U32},small: {U32.is_lt(e,1) == t : Bool}) ->
    {Fields.biased(h) == Bool.pick(U32,t,1,e) : U32}:
  +w = Fields.exponent(h)
  +id = Offset.max_pick(e,1)
  Equal.trans(U32,Fields.biased(h),U32.max(e,1),Bool.pick(U32,t,1,e),Equal.cong(U32,U32,v => U32.max(v,1),w,e,exp),
    Equal.trans(U32,U32.max(e,1),Bool.pick(U32,U32.is_lt(e,1),1,e),Bool.pick(U32,t,1,e),id,
      Equal.cong(Bool,U32,v => Bool.pick(U32,v,1,e),U32.is_lt(e,1),t,small)))

def selected(+h: U32,+e: U32,+t: Bool,exp: {Fields.exponent(h) == e : U32},small: {U32.is_lt(e,1) == t : Bool},
    fields: Fields.FieldProof<h,U32.is_lt(Fields.exponent(h),1)>) -> {Fields.high(h) == Bool.pick(U32,t,Sig.fraction(h),U.sig_word(h)) : U32}:
  Fields.FieldProof{_,_,eq} = fields
  +p = U32.is_lt(Fields.exponent(h),1)
  +q = U32.is_lt(e,1)
  +cast = Equal.trans(Bool,p,q,t,Equal.cong(U32,Bool,v => U32.is_lt(v,1),Fields.exponent(h),e,exp),small)
  Equal.trans(U32,Fields.high(h),Bool.pick(U32,p,Sig.fraction(h),U.sig_word(h)),Bool.pick(U32,t,Sig.fraction(h),U.sig_word(h)),eq,
    Equal.cong(Bool,U32,v => Bool.pick(U32,v,Sig.fraction(h),U.sig_word(h)),p,t,cast))

def fin_at(+h: U32,+e: U32,exp: {Fields.exponent(h) == e : U32},fit: N.lt(U32.to_nat(e),U32.to_nat(2047))) -> {M.exponent_all(h) == False{} : Bool}:
  Equal.trans(Bool,M.exponent_all(h),U32.is_eq(e,2047),False{},Equal.cong(U32,Bool,t => U32.is_eq(t,2047),Fields.exponent(h),e,exp),
    exp_not_cut(e,2047,U32.is_eq(e,2047),fit,{==}))

def normal_nonzero(+h: U32,+e: U32,+b: U32,exp: {Fields.exponent(h) == e : U32},nz: {U32.is_zero(e) == False{} : Bool}) ->
    {Packed.zero(h,b) == False{} : Bool}:
  +both = Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(b))
  Equal.trans(Bool,Packed.zero(h,b),Bool.and(U32.is_zero(e),both),False{},
    Equal.cong(U32,Bool,u => Bool.and(U32.is_zero(u),both),Fields.exponent(h),e,exp),
    Equal.cong(Bool,Bool,t => Bool.and(t,both),U32.is_zero(e),False{},nz))

def sub_nonzero(+base: Nat,+h: U32,+a: U32,+b: U32,exp: {Fields.exponent(h) == 0 : U32},frac: {Sig.fraction(h) == a : U32},
    bp: N.lt(0n,base),whole: N.lt(0n,W.rank(base,F.W2{a,b}))) -> {Packed.zero(h,b) == False{} : Bool}:
  +pair = Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(b))
  +zero = Bool.and(U32.is_zero(a),U32.is_zero(b))
  +rank = W.rank(base,F.W2{a,b})
  Equal.trans(Bool,Packed.zero(h,b),pair,False{},
    Equal.cong(U32,Bool,u => Bool.and(U32.is_zero(u),pair),Fields.exponent(h),0,exp),
    Equal.trans(Bool,pair,zero,False{},Equal.cong(U32,Bool,u => Bool.and(U32.is_zero(u),U32.is_zero(b)),Sig.fraction(h),a,frac),
      Equal.trans(Bool,zero,Nat.is_eq(rank,0n),False{},Pack.zero_rank(a,b,base,bp),Operand.nat_nz(rank,whole))))

def from_normal(+base: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+ep: N.lt(0n,U32.to_nat(e)),fit: N.lt(U32.to_nat(e),U32.to_nat(2047)),
    lo: N.le(L.pow2(20n),U32.to_nat(a)),hi: N.lt(U32.to_nat(a),Nat.double(L.pow2(20n))),bits: Bits.PackedBits<s,e,a,b>) -> Decoded<base,s,e,a,b,e>:
  Bits.PackedBits{sgn,+exp,frac} = bits
  +h = F.F64.hi(F.F64.pack(F.u01(s),e,a,b))
  +finite = fin_at(h,e,exp,fit)
  +e_nz = Operand.word_nz(e,ep)
  +not_tiny = positive_exp(e,ep)
  +zero = normal_nonzero(h,e,b,exp,e_nz)
  +sig = Equal.trans(U32,Fields.high(h),U.sig_word(h),a,selected(h,e,False{},exp,not_tiny,Fields.exact(h,finite)),Bits.normal_sig(h,a,frac,lo,hi))
  Decoded{sgn,finite,zero,biased_at(h,e,False{},exp,not_tiny),sig}

def sub_value(+a: U32,+out: U32,+cap: Nat,small: N.lt(U32.to_nat(a),cap),
    rem: {U32.to_nat(out) == Nat.mod(U32.to_nat(a),cap) : Nat}) -> {out == a : U32}:
  +n = U32.to_nat(a)
  L.u32_to_nat_inj(out,a,Equal.trans(Nat,U32.to_nat(out),Nat.mod(n,cap),n,rem,N.mod_eq_of_lt(n,cap,small)))

def sub_fraction(+a: U32,small: N.lt(U32.to_nat(a),L.pow2(20n))) -> {Sig.fraction(a) == a : U32}:
  +word = Field.word(a)
  +n = U32.to_nat(a)
  +cap = L.pow2(20n)
  +x = Word.to_nat(32n,Field.low(32n,20n,word))
  +m = Word.to_nat(32n,word)
  +rank = Equal.trans(Nat,U32.to_nat(Sig.fraction(a)),x,Nat.mod(n,cap),Sig.fraction_value(a),
    Equal.trans(Nat,x,Nat.mod(m,cap),Nat.mod(n,cap),Field.low_mod(32n,20n,word),
      Equal.cong(Nat,Nat,q => Nat.mod(q,cap),m,n,Field.word_nat(a))))
  sub_value(a,Sig.fraction(a),cap,small,rank)

def from_sub(+base: Nat,+s: Bool,+a: U32,+b: U32,bp: N.lt(0n,base),
    small: N.lt(U32.to_nat(a),L.pow2(20n)),whole: N.lt(0n,W.rank(base,F.W2{a,b})),
    finite_exp: N.lt(U32.to_nat(0),U32.to_nat(2047)),bits: Bits.PackedBits<s,0,a,b>) -> Decoded<base,s,0,a,b,1>:
  Bits.PackedBits{sgn,+exp,frac} = bits
  +h = F.F64.hi(F.F64.pack(F.u01(s),0,a,b))
  +finite = fin_at(h,0,exp,finite_exp)
  +fraction = Equal.trans(U32,Sig.fraction(h),Sig.fraction(a),a,frac,sub_fraction(a,small))
  +coeff = Equal.trans(U32,Fields.high(h),Sig.fraction(h),a,selected(h,0,True{},exp,{==},Fields.exact(h,finite)),fraction)
  +nz = sub_nonzero(base,h,a,b,exp,fraction,bp,whole)
  Decoded{sgn,finite,nz,biased_at(h,0,True{},exp,{==}),coeff}
