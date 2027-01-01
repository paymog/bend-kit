import Base
import ./f64.bend as F
import ./trunc-model.bend as TruncModel
import ./div-round-model.bend as DivModel
import ./mul-round-model.bend as MulModel
import ./add-round-model.bend as AddModel
import ./sqrt-round-model.bend as SqrtModel
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

law trunc_fractional_bits:
  for x: F.F64
  for nn: {F.F64.is_nan(x) == False{} : Bool}
  {F.F64.trunc(x) == TruncModel.truncate(x) : F.F64}

# For finite inputs the result has no fractional bits; infinities stay unchanged.
law trunc_rounds_toward_zero:
  for +x: F.F64
  for +nn: {F.F64.is_nan(x) == False{} : Bool}
  {TruncModel.floor_ceil(TruncModel.is_negative(x),x) == F.F64.trunc(x) : F.F64} &
  {TruncModel.truncate(F.F64.trunc(x)) == F.F64.trunc(x) : F.F64}

# Floor and ceil bound every non-NaN input and have no fractional bits.
law floor_ceil_integral_bounds:
  for +x: F.F64
  for nn: {F.F64.is_nan(x) == False{} : Bool}
  {F.F64.is_le(F.F64.floor(x),x) == True{} : Bool} &
  {F.F64.is_le(x,F.F64.ceil(x)) == True{} : Bool} &
  {TruncModel.truncate(F.F64.floor(x)) == F.F64.floor(x) : F.F64} &
  {TruncModel.truncate(F.F64.ceil(x)) == F.F64.ceil(x) : F.F64}

# Every bit pattern obeys the multiplication class rules or the exact nearest-even cell.
law mul_rounds_to_nearest_even:
  for +a: F.F64
  for +b: F.F64
  MulModel.Correct_at(L.pow2(32n),1075n,Nat.sub(L.pow2(54n),1n),970n,L.pow2(16n),a,b,F.F64.mul(a,b))

# Round the exact binary64 sum to nearest, ties to even; include all exceptional bit patterns.
law add_correctly_rounded:
  for a: F.F64
  for b: F.F64
  AddModel.Correct(L.pow2(32n),U32.to_nat(5235),a,b,F.F64.add(a,b))

law sub_correctly_rounded:
  for a: F.F64
  for b: F.F64
  AddModel.CorrectSub(L.pow2(32n),U32.to_nat(5235),a,b,F.F64.sub(a,b))

law div_correctly_rounded:
  for +a: F.F64
  for +b: F.F64
  DivModel.Correct_at(L.pow2(32n),1075n,Nat.sub(L.pow2(54n),1n),970n,L.pow2(16n),a,b,F.F64.div(a,b))

law read_show:
  for +x: F.F64
  for nn: {F.F64.is_nan(x) == False{} : Bool}
  {F.F64.read(F.F64.show(x)) == Some{x} : Maybe<&2,F.F64>}

# Compare the exact input with squared binary64 midpoints, including at binade edges.
law sqrt_rounds_to_nearest_even:
  for +a: F.F64
  SqrtModel.Correct_at(L.pow2(32n),1077n,a,F.F64.sqrt(a))
