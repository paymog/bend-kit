import Base
import ./f64.bend as F
import ./mul-round-model.bend as R
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-reader-repack-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

# Measure both finite operands in the same dyadic unit, 2^-5235.
def magnitude_at(+base: Nat,+h: U32,+l: U32) -> Nat:
  Nat.mul(R.mantissa(base,h,l),L.pow2(Nat.add(U32.to_nat(Fields.biased(h)),4160n)))

def rounds(+sign: U32,+C: Nat,+D: Nat,+out: F.F64) -> Type:
  match out:
    case F.F64{+h,+l}:
      {Bits.sign(h) == sign : U32} &
      R.midpoint_with(R.exponent_all(h),Packed.zero(h,l),h,l,C,D,L.pow2(1075n),Nat.mul(Nat.sub(L.pow2(54n),1n),L.pow2(970n)),L.pow2(16n))


def opposite(order: Cmp,+sa: U32,+sb: U32,+x: Nat,+y: Nat,+den: Nat,+out: F.F64) -> Type:
  match order:
    case LT{}: rounds(sb,Nat.sub(y,x),den,out)
    case EQ{}: {out == F.F64{0,0} : F.F64}
    case GT{}: rounds(sa,Nat.sub(x,y),den,out)

def finite_nonzero(same: Bool,+sa: U32,+sb: U32,+x: Nat,+y: Nat,+den: Nat,+out: F.F64) -> Type:
  match same:
    case True{}: rounds(sa,Nat.add(x,y),den,out)
    case False{}: opposite(Nat.cmp(x,y),sa,sb,x,y,den,out)

def zeros(+sa: U32,+sb: U32) -> F.F64:
  F.F64.zero.sign(F.u01(Bool.and(U32.is_eq(sa,1),U32.is_eq(sb,1))))

def finite(za: Bool,zb: Bool,+ah: U32,+al: U32,+bh: U32,+bl: U32,+sa: U32,+sb: U32,+base: Nat,+bias: Nat,+out: F.F64) -> Type:
  match za zb:
    case True{} True{}: {out == zeros(sa,sb) : F.F64}
    case True{} False{}: {out == F.F64{bh,bl} : F.F64}
    case False{} True{}: {out == F.F64{ah,al} : F.F64}
    case False{} False{}:
      finite_nonzero(U32.is_eq(sa,sb),sa,sb,magnitude_at(base,ah,al),magnitude_at(base,bh,bl),L.pow2(bias),out)

def infinities(same: Bool,+s: U32,+out: F.F64) -> Type:
  match same:
    case True{}: {out == F.F64.inf.sign(s) : F.F64}
    case False{}: {out == F.F64.nan() : F.F64}

def classes(a: F.Cls,b: F.Cls,+ah: U32,+al: U32,+bh: U32,+bl: U32,+base: Nat,+bias: Nat,+out: F.F64) -> Type:
  match a b:
    case F.Nan{} _: {out == F.F64.nan() : F.F64}
    case _ F.Nan{}: {out == F.F64.nan() : F.F64}
    case F.Inf{} F.Inf{}: infinities(U32.is_eq(Bits.sign(ah),Bits.sign(bh)),Bits.sign(ah),out)
    case F.Inf{} F.Fin{}: {out == F.F64.inf.sign(Bits.sign(ah)) : F.F64}
    case F.Fin{} F.Inf{}: {out == F.F64.inf.sign(Bits.sign(bh)) : F.F64}
    case F.Fin{} F.Fin{}: finite(Packed.zero(ah,al),Packed.zero(bh,bl),ah,al,bh,bl,Bits.sign(ah),Bits.sign(bh),base,bias,out)

def Correct(+base: Nat,+bias: Nat,a: F.F64,b: F.F64,+out: F.F64) -> Type:
  match a b:
    case F.F64{+ah,+al} F.F64{+bh,+bl}: classes(R.class(ah,al),R.class(bh,bl),ah,al,bh,bl,base,bias,out)

def flip_sign(x: F.F64) -> F.F64:
  match x:
    case F.F64{h,l}: F.F64{U32.xor(h,2147483648),l}

def CorrectSub(+base: Nat,+bias: Nat,+a: F.F64,+b: F.F64,+out: F.F64) -> Type:
  Correct(base,bias,a,flip_sign(b),out)
