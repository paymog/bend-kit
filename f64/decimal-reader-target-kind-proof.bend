import Base
import ./f64.bend as F
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-reader-signed-offset-proof.bend as Signed
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import ./trunc-proof.bend as T
import ../bytes/append-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def frac_zero(+h: U32,+l: U32) -> Bool: Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l))

type TargetKind<-h: U32,-l: U32> is Data:
  Tiny{exp: {U.exp_word(h) == 0 : U32},bias: {Fields.biased(h) == 1 : U32},sym: {Fields.near(h,l) == False{} : Bool}}
  Bottom{exp: {U.exp_word(h) == 1 : U32},bias: {Fields.biased(h) == 1 : U32},sym: {Fields.near(h,l) == False{} : Bool}}
  Interior{above: N.lt(1n,U32.to_nat(U.exp_word(h))),bias: {Fields.biased(h) == U.exp_word(h) : U32},
    nz: {frac_zero(h,l) == False{} : Bool},sym: {Fields.near(h,l) == False{} : Bool}}
  Boundary{above: N.lt(1n,U32.to_nat(U.exp_word(h))),bias: {Fields.biased(h) == U.exp_word(h) : U32},
    frac: {Sig.fraction(h) == 0 : U32},low: {l == 0 : U32},asym: {Fields.near(h,l) == True{} : Bool}}

def right_false(z: Bool) -> {Bool.and(z,False{}) == False{} : Bool}:
  match z:
    case True{}: {==}
    case False{}: {==}

def bias_at(+h: U32,+small: Bool,split: {U32.is_lt(Fields.exponent(h),1) == small : Bool}) ->
    {Fields.biased(h) == Bool.pick(U32,small,1,Fields.exponent(h)) : U32}:
  +e = Fields.exponent(h)
  Equal.trans(U32,Fields.biased(h),Bool.pick(U32,U32.is_lt(e,1),1,e),Bool.pick(U32,small,1,e),Offset.max_pick(e,1),
    Equal.cong(Bool,U32,k => Bool.pick(U32,k,1,e),U32.is_lt(e,1),small,split))

def near_at(+h: U32,+l: U32,+b: Bool,eq: {U32.is_gt(Fields.exponent(h),1) == b : Bool}) ->
    {Fields.near(h,l) == Bool.and(frac_zero(h,l),b) : Bool}:
  Equal.cong(Bool,Bool,k => Bool.and(frac_zero(h,l),k),U32.is_gt(Fields.exponent(h),1),b,eq)

def slots(hi: Bool,lo: Bool,+h: U32,+l: U32,
    check_hi: {U32.is_zero(Sig.fraction(h)) == hi : Bool},check_lo: {U32.is_zero(l) == lo : Bool},
    above: N.lt(1n,U32.to_nat(U.exp_word(h))),bias: {Fields.biased(h) == U.exp_word(h) : U32},
    eq: {frac_zero(h,l) == Bool.and(hi,lo) : Bool},full: {Fields.near(h,l) == Bool.and(Bool.and(hi,lo),True{}) : Bool}) -> TargetKind<h,l>:
  match hi lo:
    case True{} True{}: Boundary{above,bias,W.u32_eq_true(Sig.fraction(h),0,check_hi),W.u32_eq_true(l,0,check_lo),full}
    case False{} _: Interior{above,bias,eq,full}
    case True{} False{}: Interior{above,bias,eq,full}

def actual(hi: Bool,lo: Bool,+h: U32,+l: U32,
    +check_hi: {U32.is_zero(Sig.fraction(h)) == hi : Bool},+check_lo: {U32.is_zero(l) == lo : Bool},
    above: N.lt(1n,U32.to_nat(U.exp_word(h))),bias: {Fields.biased(h) == U.exp_word(h) : U32},
    gate: {U32.is_gt(Fields.exponent(h),1) == True{} : Bool}) -> TargetKind<h,l>:
  +v = U32.is_zero(Sig.fraction(h))
  +w = U32.is_zero(l)
  +z = frac_zero(h,l)
  +eq = Equal.trans(Bool,z,Bool.and(hi,w),Bool.and(hi,lo),
    Equal.cong(Bool,Bool,t => Bool.and(t,w),v,hi,check_hi),Equal.cong(Bool,Bool,t => Bool.and(hi,t),w,lo,check_lo))
  +full = Equal.trans(Bool,Fields.near(h,l),Bool.and(z,True{}),Bool.and(Bool.and(hi,lo),True{}),near_at(h,l,True{},gate),
    Equal.cong(Bool,Bool,t => Bool.and(t,True{}),z,Bool.and(hi,lo),eq))
  slots(hi,lo,h,l,check_hi,check_lo,above,bias,eq,full)

def greater(e: Nat,high: {Cmp.is_gt(Nat.cmp(e,1n)) == True{} : Bool}) -> N.lt(1n,e):
  match e:
    case 0n: Empty.absurd(N.lt(1n,0n),T.false_true(high))
    case 1n: Empty.absurd(N.lt(1n,1n),T.false_true(high))
    case 2n+p: {==}

def classify(c: Cmp,+h: U32,+l: U32,test: {U32.cmp(Fields.exponent(h),1) == c : Cmp},
    +low: {U32.is_lt(Fields.exponent(h),1) == Cmp.is_lt(c) : Bool},
    +high: {U32.is_gt(Fields.exponent(h),1) == Cmp.is_gt(c) : Bool}) -> TargetKind<h,l>:
  match c:
    case LT{}:
      +e = Fields.exponent(h)
      +rank : N.lt(U32.to_nat(e),1n) = (%L.u32_is_lt_nat(e,1) : {_ == True{} : Bool}; low)
      Tiny{Fields.zero_eq(e,rank),bias_at(h,True{},low),Equal.trans(Bool,Fields.near(h,l),Bool.and(frac_zero(h,l),False{}),False{},near_at(h,l,False{},high),right_false(frac_zero(h,l)))}
    case EQ{}:
      +e = Fields.exponent(h)
      +same = W.u32_eq_true(e,1,Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(e,1),EQ{},test))
      Bottom{same,Equal.trans(U32,Fields.biased(h),e,1,bias_at(h,False{},low),same),
        Equal.trans(Bool,Fields.near(h,l),Bool.and(frac_zero(h,l),False{}),False{},near_at(h,l,False{},high),right_false(frac_zero(h,l)))}
    case GT{}:
      +e = Fields.exponent(h)
      +p = Equal.cong(Cmp,Bool,Cmp.is_gt,U32.cmp(e,1),Nat.cmp(U32.to_nat(e),1n),L.u32_cmp_nat(e,1))
      +rank : {Cmp.is_gt(Nat.cmp(U32.to_nat(e),1n)) == True{} : Bool} = Equal.trans(Bool,Cmp.is_gt(Nat.cmp(U32.to_nat(e),1n)),U32.is_gt(e,1),True{},Equal.sym(Bool,U32.is_gt(e,1),Cmp.is_gt(Nat.cmp(U32.to_nat(e),1n)),p),high)
      +gt = greater(U32.to_nat(e),rank)
      actual(U32.is_zero(Sig.fraction(h)),U32.is_zero(l),h,l,{==},{==},gt,bias_at(h,False{},low),high)

def at(c: Cmp,+h: U32,+l: U32,+test: {U32.cmp(Fields.exponent(h),1) == c : Cmp}) -> TargetKind<h,l>:
  +e = Fields.exponent(h)
  classify(c,h,l,test,Equal.cong(Cmp,Bool,Cmp.is_lt,U32.cmp(e,1),c,test),Equal.cong(Cmp,Bool,Cmp.is_gt,U32.cmp(e,1),c,test))

def exact(+h: U32,+l: U32) -> TargetKind<h,l>:
  at(U32.cmp(Fields.exponent(h),1),h,l,{==})
