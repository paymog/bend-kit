import Base
import ./f64.bend as F
import ./mul-round-model.bend as Round
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-reader-repack-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

# A finite magnitude is mantissa * 2^(biased exponent - 1075).
# The common 1075 cancels in the exact quotient.
def scaled_operand(+base: Nat,+h: U32,+l: U32) -> Nat:
  Nat.mul(Round.mantissa(base,h,l),L.pow2(U32.to_nat(Fields.biased(h))))

def finite(numerator_zero: Bool,denominator_zero: Bool,+s: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,+out: F.F64) -> Type:
  match numerator_zero denominator_zero:
    case True{} True{}: {out == F.F64.nan() : F.F64}
    case False{} True{}: {out == F.F64.inf.sign(s) : F.F64}
    case True{} False{}: {out == F.F64.zero.sign(s) : F.F64}
    case False{} False{}: Round.rne_with(s,C,D,z,o,radix,out)

def classify(a: F.Cls,b: F.Cls,+ah: U32,+al: U32,+bh: U32,+bl: U32,+s: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,+out: F.F64) -> Type:
  match a b:
    case F.Nan{} _: {out == F.F64.nan() : F.F64}
    case _ F.Nan{}: {out == F.F64.nan() : F.F64}
    case F.Inf{} F.Inf{}: {out == F.F64.nan() : F.F64}
    case F.Inf{} F.Fin{}: {out == F.F64.inf.sign(s) : F.F64}
    case F.Fin{} F.Inf{}: {out == F.F64.zero.sign(s) : F.F64}
    case F.Fin{} F.Fin{}: finite(Packed.zero(ah,al),Packed.zero(bh,bl),s,C,D,z,o,radix,out)

def bits(+base: Nat,+z: Nat,+o: Nat,+radix: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,+out: F.F64) -> Type:
  classify(Round.class(ah,al),Round.class(bh,bl),ah,al,bh,bl,U32.xor(Bits.sign(ah),Bits.sign(bh)),
    scaled_operand(base,ah,al),scaled_operand(base,bh,bl),z,o,radix,out)

def Correct_at(+base: Nat,+zp: Nat,+coef: Nat,+op: Nat,+radix: Nat,a: F.F64,b: F.F64,+out: F.F64) -> Type:
  match a b:
    case F.F64{+ah,+al} F.F64{+bh,+bl}:
      bits(base,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,ah,al,bh,bl,out)
