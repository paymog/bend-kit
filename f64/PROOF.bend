import Base
import ./f64.bend as F
import ./LAWS.bend as Laws
import ./trunc-proof.bend as Trunc
import ./trunc-direction-proof.bend as Direction
import ./trunc-integral-proof.bend as Integral
import ./floor-ceil-proof.bend as FloorCeil
import ./decimal-read-show-reader-proof.bend as ReadShow
import ./mul-round-proof.bend as Mul
import ./add-headline-proof.bend as Add

def Laws.trunc_fractional_bits(x, nn):
  Trunc.exact(x, nn)

def Laws.trunc_rounds_toward_zero(x, nn):
  (Direction.direction(x,nn),Integral.integral(x,nn))

def Laws.floor_ceil_integral_bounds(x, nn):
  FloorCeil.exact(x, nn)

def Laws.mul_rounds_to_nearest_even(a,b):
  Mul.exact(a,b)

def Laws.add_correctly_rounded(a,b):
  Add.add(a,b)

def Laws.sub_correctly_rounded(a,b):
  Add.sub(a,b)

def Laws.div_third():
  {==}

def Laws.div_by_zero():
  {==}

def Laws.div_zero_zero():
  {==}

def Laws.eq_signed_zero():
  {==}

def Laws.nan_not_eq():
  {==}

def Laws.lt_sign():
  {==}

def Laws.read_show(x, nn):
  ReadShow.exact(x, nn)

def Laws.read_tie():
  {==}

def Laws.read_neg_exp():
  {==}

def Laws.read_overflow():
  {==}

def Laws.read_inf():
  {==}

def Laws.read_no_digits():
  {==}

def Laws.read_no_exp_digits():
  {==}

def Laws.sqrt_four():
  {==}

def Laws.sqrt_two():
  {==}

def Laws.sqrt_min_subnormal():
  {==}

def Laws.sqrt_max_finite():
  {==}

def Laws.sqrt_neg_zero():
  {==}

def Laws.sqrt_negative():
  {==}

def Laws.sqrt_inf():
  {==}

def Laws.sqrt_neg_inf():
  {==}

def Laws.sqrt_nan():
  {==}

def Laws.to_u32_max():
  {==}

def Laws.to_u32_overflow():
  {==}

def Laws.to_u32_neg_half():
  {==}

def Laws.to_u32_neg_one():
  {==}

def Laws.to_u32_nan():
  {==}

def Laws.to_u32_inf():
  {==}

def Laws.to_u32_neg_inf():
  {==}

def Laws.to_u32_fraction():
  {==}

def Laws.to_u32_word_boundary():
  {==}

def Laws.to_u32_subnormal():
  {==}
