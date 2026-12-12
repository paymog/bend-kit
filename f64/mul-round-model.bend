import Base
import ./f64.bend as F
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-nearest-proof.bend as W
import ./round-significand-proof.bend as Sig
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def empty_fraction(+h: U32,+l: U32) -> Bool:
  Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l))

def exponent_all(+h: U32) -> Bool: U32.is_eq(Fields.exponent(h),2047)

def mantissa(+base: Nat,+h: U32,+l: U32) -> Nat:
  W.rank(base,F.W2{Fields.high(h),l})

def pow_num(+h: U32) -> Nat: Offset.plus(Fields.biased(h),1075)
def pow_den(+h: U32) -> Nat: Offset.minus(Fields.biased(h),1075)

def numerator_at(+base: Nat,+a: U32,+al: U32,+b: U32,+bl: U32) -> Nat:
  Nat.mul(Nat.mul(mantissa(base,a,al),mantissa(base,b,bl)),L.pow2(Nat.add(pow_num(a),pow_num(b))))

def numerator(+a: U32,+al: U32,+b: U32,+bl: U32) -> Nat:
  numerator_at(L.pow2(32n),a,al,b,bl)

def denominator(+a: U32,+b: U32) -> Nat:
  L.pow2(Nat.add(pow_den(a),pow_den(b)))

# Halfway between the greatest finite number and the first wider binade.
def overflow_midpoint() -> Nat:
  Nat.mul(Nat.sub(L.pow2(54n),1n),L.pow2(970n))

def midpoint_with(big: Bool,zero: Bool,+h: U32,+l: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat) -> Type:
  match big zero:
    case True{} _:
      {empty_fraction(h,l) == True{} : Bool} & N.le(Nat.mul(o,D),C)
    case False{} True{}:
      N.le(Nat.mul(C,z),D)
    case False{} False{}:
      Mid.rational_at(Packed.parity(l),Print.seed(L.pow2(16n),Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)),C,D)

# Keep native cutoff terms inside their branches (bendlang/bend#1071).
def midpoint_at(big: Bool,zero: Bool,+h: U32,+l: U32,+C: Nat,+D: Nat) -> Type:
  match big zero:
    case True{} _:
      {empty_fraction(h,l) == True{} : Bool} & N.le(Nat.mul(overflow_midpoint(),D),C)
    case False{} True{}:
      N.le(Nat.mul(C,L.pow2(1075n)),D)
    case False{} False{}:
      Mid.rational_at(Packed.parity(l),Print.seed(L.pow2(16n),Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)),C,D)

def rne_with(+sign: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,out: F.F64) -> Type:
  match out:
    case F.F64{+h,+l}:
      {Bits.sign(h) == sign : U32} & midpoint_with(exponent_all(h),Packed.zero(h,l),h,l,C,D,z,o)

def rne(+sign: U32,+C: Nat,+D: Nat,out: F.F64) -> Type:
  match out:
    case F.F64{+h,+l}:
      {Bits.sign(h) == sign : U32} & midpoint_at(exponent_all(h),Packed.zero(h,l),h,l,C,D)

def class_at(ex_all: Bool,empty: Bool) -> F.Cls:
  match ex_all empty:
    case True{} True{}: F.Inf{}
    case True{} False{}: F.Nan{}
    case False{} _: F.Fin{}

def class(+h: U32,+l: U32) -> F.Cls:
  class_at(exponent_all(h),empty_fraction(h,l))

def finite_result(az: Bool,bz: Bool,+s: U32,+C: Nat,+D: Nat,+out: F.F64) -> Type:
  match az bz:
    case True{} _: {out == F.F64.zero.sign(s) : F.F64}
    case False{} True{}: {out == F.F64.zero.sign(s) : F.F64}
    case False{} False{}: rne(s,C,D,out)

def infinite_at(z: Bool,+s: U32,+out: F.F64) -> Type:
  match z:
    case True{}: {out == F.F64.nan() : F.F64}
    case False{}: {out == F.F64.inf.sign(s) : F.F64}

def by_class_with(a: F.Cls,b: F.Cls,+ah: U32,+al: U32,+bh: U32,+bl: U32,+s: U32,+C: Nat,+D: Nat,+out: F.F64) -> Type:
  match a b:
    case F.Nan{} _: {out == F.F64.nan() : F.F64}
    case _ F.Nan{}: {out == F.F64.nan() : F.F64}
    case F.Inf{} F.Inf{}: {out == F.F64.inf.sign(s) : F.F64}
    case F.Inf{} F.Fin{}: infinite_at(Packed.zero(bh,bl),s,out)
    case F.Fin{} F.Inf{}: infinite_at(Packed.zero(ah,al),s,out)
    case F.Fin{} F.Fin{}: finite_result(Packed.zero(ah,al),Packed.zero(bh,bl),s,C,D,out)

def by_class(+a: F.Cls,+b: F.Cls,+ah: U32,+al: U32,+bh: U32,+bl: U32,+s: U32,+out: F.F64) -> Type:
  by_class_with(a,b,ah,al,bh,bl,s,numerator(ah,al,bh,bl),denominator(ah,bh),out)

def Correct(a: F.F64,b: F.F64,+out: F.F64) -> Type:
  match a b:
    case F.F64{+ah,+al} F.F64{+bh,+bl}:
      by_class(class(ah,al),class(bh,bl),ah,al,bh,bl,U32.xor(Bits.sign(ah),Bits.sign(bh)),out)
