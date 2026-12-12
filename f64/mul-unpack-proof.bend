import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-reader-repack-proof.bend as Bits
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def mantissa(+h: U32,+l: U32) -> F.W2: F.W2{Fields.high(h),l}
def exponent(+h: U32) -> U32: U32.add(Fields.biased(h),4096)

def parts(c: F.Cls,+h: U32,+l: U32) -> F.Parts:
  match c:
    case F.Nan{}: F.Parts{F.Nan{},0,0,F.W2{0,0}}
    case F.Inf{}: F.Parts{F.Inf{},Bits.sign(h),0,F.W2{0,0}}
    case F.Fin{}: F.Parts{F.Fin{},Bits.sign(h),exponent(h),mantissa(h,l)}

def no_smaller(n: Nat) -> {Cmp.is_lt(Nat.cmp(n,0n)) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def nat_tiny(n: Nat) -> {Nat.is_eq(n,0n) == Nat.is_lt(n,1n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.sym(Bool,Cmp.is_lt(Nat.cmp(p,0n)),False{},no_smaller(p))

def tiny(+e: U32) -> {U32.is_zero(e) == U32.is_lt(e,1) : Bool}:
  +n = U32.to_nat(e)
  Equal.trans(Bool,U32.is_zero(e),Nat.is_eq(n,0n),U32.is_lt(e,1),L.u32_is_eq_nat(e,0),
    Equal.trans(Bool,Nat.is_eq(n,0n),Nat.is_lt(n,1n),U32.is_lt(e,1),nat_tiny(n),
      Equal.sym(Bool,U32.is_lt(e,1),Nat.is_lt(n,1n),L.u32_is_lt_nat(e,1))))

def sub_at(z: Bool,+h: U32,+l: U32,
    bias: {Fields.biased(h) == Bool.pick(U32,z,1,Fields.exponent(h)) : U32},
    mantissa: {Fields.high(h) == Bool.pick(U32,z,Sig.fraction(h),U.sig_word(h)) : U32}) ->
    {F.unpack.sub(z,Fields.exponent(h),h,l) == parts(F.Fin{},h,l) : F.Parts}:
  match z:
    case True{}:
      %Equal.sym(U32,Fields.biased(h),1,bias) : {F.unpack.sub(True{},Fields.exponent(h),h,l) == F.Parts{F.Fin{},Bits.sign(h),U32.add(_,4096),F.W2{Fields.high(h),l}} : F.Parts}
      %Equal.sym(U32,Fields.high(h),Sig.fraction(h),mantissa) : {F.unpack.sub(True{},Fields.exponent(h),h,l) == F.Parts{F.Fin{},Bits.sign(h),4097,F.W2{_,l}} : F.Parts}
      {==}
    case False{}:
      %Equal.sym(U32,Fields.biased(h),Fields.exponent(h),bias) : {F.unpack.sub(False{},Fields.exponent(h),h,l) == F.Parts{F.Fin{},Bits.sign(h),U32.add(_,4096),F.W2{Fields.high(h),l}} : F.Parts}
      %Equal.sym(U32,Fields.high(h),U.sig_word(h),mantissa) : {F.unpack.sub(False{},Fields.exponent(h),h,l) == F.Parts{F.Fin{},Bits.sign(h),U32.add(Fields.exponent(h),4096),F.W2{_,l}} : F.Parts}
      {==}

def finite(+h: U32,+l: U32,c: Fields.FieldProof<h,U32.is_lt(Fields.exponent(h),1)>) ->
    {F.unpack.sub(U32.is_zero(Fields.exponent(h)),Fields.exponent(h),h,l) == parts(F.Fin{},h,l) : F.Parts}:
  Fields.FieldProof{_,_,rank} = c
  +e = Fields.exponent(h)
  Equal.trans(F.Parts,F.unpack.sub(U32.is_zero(e),e,h,l),F.unpack.sub(U32.is_lt(e,1),e,h,l),parts(F.Fin{},h,l),
    Equal.cong(Bool,F.Parts,z => F.unpack.sub(z,e,h,l),U32.is_zero(e),U32.is_lt(e,1),tiny(e)),
    sub_at(U32.is_lt(e,1),h,l,Offset.max_pick(e,1),rank))

def nan_at(z: Bool,+h: U32,+l: U32) -> {F.unpack.nan(z,h) == parts(M.class_at(True{},z),h,l) : F.Parts}:
  match z:
    case True{}: {==}
    case False{}: {==}

def classify(all: Bool,+h: U32,+l: U32,test: {M.exponent_all(h) == all : Bool}) ->
    {F.unpack.special(all,U32.is_zero(Fields.exponent(h)),Fields.exponent(h),h,l) == parts(M.class_at(all,M.empty_fraction(h,l)),h,l) : F.Parts}:
  match all:
    case True{}: nan_at(M.empty_fraction(h,l),h,l)
    case False{}: finite(h,l,Fields.exact(h,test))

def exact(+h: U32,+l: U32) -> {F.unpack(h,l) == parts(M.class(h,l),h,l) : F.Parts}:
  classify(M.exponent_all(h),h,l,{==})
