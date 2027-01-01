import Base
import ./f64.bend as F
import ./decimal-reader-denominator-proof.bend as Den
def with_bits(+s: U32,+d: List<&2,U32>,+den: List<&2,U32>,+m: U32,+goal: F.F64,
    proof: {F.Rd.neg.go(U32.is_ge(U32.add(F.Big.bits(den),66),F.Big.bits(d)),d,den,F.Big.bits(d),F.Big.bits(den),
      F.Rd.neg.parse(s,F.Rd.neg.exponent(F.Big.bits(d),F.Big.bits(den),m),68n,67)) == goal : F.F64}) ->
    {F.Rd.neg.s(s,d,den,m) == goal : F.F64}:
  proof

def with_denominator(+s: U32,+d: List<&2,U32>,+m: U32,+goal: F.F64,
    proof: {F.Rd.neg.s(s,d,Den.limbs(m),m) == goal : F.F64}) -> {F.Rd.neg(s,d,m) == goal : F.F64}:
  proof
