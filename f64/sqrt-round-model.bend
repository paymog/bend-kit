import Base
import ./f64.bend as F
import ./mul-round-model.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Bits
import ./decimal-reader-repack-proof.bend as Sign
import ./decimal-print-interval-proof.bend as End
import ./sqrt-midpoint-proof.bend as Mid
import ./sqrt-binade-proof.bend as Edge
import ./sqrt-restoring-math-proof.bend as Root
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Scale x and the squared midpoints by 2^2152. A normal output's half-ULP is 2^(biased_exponent - 1076).
def coordinate(+base: Nat,+bias: Nat,+h: U32,+l: U32) -> Nat:
  Nat.mul(Packed.mantissa(base,h,l),L.pow2(Nat.add(U32.to_nat(Fields.biased(h)),bias)))

def lower(edge: Bool,+m: Nat,+scale: Nat,+x: Nat,+even: Bool) -> Type:
  match edge:
    case False{}: {End.below(even,Nat.mul(Mid.lower(m),scale),x) == True{} : Bool}
    case True{}: {End.below(even,Nat.mul(Edge.lower(m),scale),Root.quad(x)) == True{} : Bool}

def Positive(+base: Nat,+x: Nat,out: F.F64) -> Type:
  match out:
    case F.F64{+h,+l}:
      +b = U32.to_nat(Fields.biased(h))
      +m = Packed.mantissa(base,h,l)
      +scale = L.pow2(Nat.double(b))
      +even = Bits.parity(l)
      {Sign.sign(h) == 0 : U32} & N.lt(1n,b) & N.lt(b,U32.to_nat(2047)) &
        lower(Packed.empty_fraction(h,l),m,scale,x,even) & {End.below(even,x,Nat.mul(Mid.mid(m),scale)) == True{} : Bool}

def finite(z: Bool,positive: Bool,+base: Nat,+bias: Nat,+h: U32,+l: U32,+out: F.F64) -> Type:
  match z positive:
    case True{} _: {out == F.F64.zero.sign(Sign.sign(h)) : F.F64}
    case False{} False{}: {out == F.F64.nan() : F.F64}
    case False{} True{}: Positive(base,coordinate(base,bias,h,l),out)

def infinity(positive: Bool,+out: F.F64) -> Type:
  match positive:
    case False{}: {out == F.F64.nan() : F.F64}
    case True{}: {out == F.F64.inf.sign(0) : F.F64}

def by_class(class: F.Cls,+base: Nat,+bias: Nat,+h: U32,+l: U32,+out: F.F64) -> Type:
  match class:
    case F.Nan{}: {out == F.F64.nan() : F.F64}
    case F.Inf{}: infinity(U32.is_zero(Sign.sign(h)),out)
    case F.Fin{}: finite(Bits.zero(h,l),U32.is_zero(Sign.sign(h)),base,bias,h,l,out)

def Correct_at(+base: Nat,+bias: Nat,x: F.F64,+out: F.F64) -> Type:
  match x:
    case F.F64{+h,+l}: by_class(Packed.class(h,l),base,bias,h,l,out)

def Correct(x: F.F64,+out: F.F64) -> Type: Correct_at(L.pow2(32n),1077n,x,out)
