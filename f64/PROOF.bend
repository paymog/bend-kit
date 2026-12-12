import Base
import ./f64.bend as F
import ./LAWS.bend as Laws
import ./trunc-proof.bend as Trunc
import ./trunc-direction-proof.bend as Direction
import ./trunc-integral-proof.bend as Integral
import ./floor-ceil-proof.bend as FloorCeil
import ./decimal-read-show-reader-proof.bend as ReadShow
import ./mul-round-proof.bend as Mul

def Laws.trunc_fractional_bits(x, nn):
  Trunc.exact(x, nn)

def Laws.trunc_rounds_toward_zero(x, nn):
  (Direction.direction(x,nn),Integral.integral(x,nn))

def Laws.floor_ceil_integral_bounds(x, nn):
  FloorCeil.exact(x, nn)

def Laws.mul_rounds_to_nearest_even(a,b):
  Mul.exact(a,b)

def Laws.add_tie():
  {==}

def Laws.add_overflow():
  {==}

def Laws.add_subnormal():
  {==}

def Laws.add_cancel():
  {==}

def Laws.add_neg_zero():
  {==}

def Laws.div_third():
  {==}

def Laws.div_by_zero():
  {==}

def Laws.div_zero_zero():
  {==}

def Laws.inf_minus_inf():
  {==}

def Laws.nan_add():
  {==}

def Laws.eq_signed_zero():
  {==}

def Laws.nan_not_eq():
  {==}

def Laws.lt_sign():
  {==}

def Laws.from_u32():
  {==}

def Laws.is_subnormal():
  {==}

def Laws.show_one():
  {==}

def Laws.show_tenth():
  {==}

def Laws.show_big():
  {==}

def Laws.show_sci():
  {==}

def Laws.show_min_subnormal():
  {==}

def Laws.show_neg_zero():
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

def Laws.floor_neg_half():
  {==}

def Laws.floor_pos_fraction():
  {==}

def Laws.floor_neg_fraction():
  {==}

def Laws.floor_pos_zero():
  {==}

def Laws.floor_neg_zero():
  {==}

def Laws.floor_below_large():
  {==}

def Laws.floor_large():
  {==}

def Laws.floor_above_large():
  {==}

def Laws.floor_neg_large():
  {==}

def Laws.floor_pos_subnormal():
  {==}

def Laws.floor_neg_subnormal():
  {==}

def Laws.floor_inf():
  {==}

def Laws.floor_neg_inf():
  {==}

def Laws.floor_signaling_nan():
  {==}

def Laws.ceil_neg_half():
  {==}

def Laws.ceil_pos_fraction():
  {==}

def Laws.ceil_neg_fraction():
  {==}

def Laws.ceil_pos_zero():
  {==}

def Laws.ceil_neg_zero():
  {==}

def Laws.ceil_below_large():
  {==}

def Laws.ceil_large():
  {==}

def Laws.ceil_above_large():
  {==}

def Laws.ceil_neg_large():
  {==}

def Laws.ceil_pos_subnormal():
  {==}

def Laws.ceil_neg_subnormal():
  {==}

def Laws.ceil_inf():
  {==}

def Laws.ceil_neg_inf():
  {==}

def Laws.ceil_signaling_nan():
  {==}

def Laws.trunc_neg_half():
  {==}

def Laws.trunc_pos_fraction():
  {==}

def Laws.trunc_neg_fraction():
  {==}

def Laws.trunc_pos_zero():
  {==}

def Laws.trunc_neg_zero():
  {==}

def Laws.trunc_below_large():
  {==}

def Laws.trunc_large():
  {==}

def Laws.trunc_above_large():
  {==}

def Laws.trunc_neg_large():
  {==}

def Laws.trunc_pos_subnormal():
  {==}

def Laws.trunc_neg_subnormal():
  {==}

def Laws.trunc_inf():
  {==}

def Laws.trunc_neg_inf():
  {==}

def Laws.trunc_signaling_nan():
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
