import Base
import ./f64.bend as F
import ../bits/field-proof.bend as W

# A normal binary64 with biased exponent e has max(1075-e, 0)
# fractional places in its stored significand. Values below one truncate to
# signed zero. Infinity has no fractional places; NaNs are outside the law.
def exponent(hi: U32) -> Nat:
  U32.to_nat(U32.and(U32.shrn(hi,20n),2047))

def cut(+k: Nat, hi: U32, lo: U32) -> F.F64:
  F.F64{U32{W.clear_low(32n,Nat.sub(k,32n),W.word(hi))}, U32{W.clear_low(32n,k,W.word(lo))}}

def choose(small: Bool, e: Nat, hi: U32, lo: U32) -> F.F64:
  match small:
    case True{}:
      F.F64{U32{W.clear_low(32n,31n,W.word(hi))},0}
    case False{}:
      cut(Nat.sub(1075n,e),hi,lo)

def truncate(x: F.F64) -> F.F64:
  match x:
    case F.F64{+hi,lo}:
      +e = exponent(hi)
      choose(Nat.is_lt(e,1023n),e,hi,lo)

def is_negative(x: F.F64) -> Bool:
  U32.is_ge(F.F64.hi(x),2147483648)

def floor_ceil(negative: Bool, x: F.F64) -> F.F64:
  match negative:
    case True{}:
      F.F64.ceil(x)
    case False{}:
      F.F64.floor(x)
