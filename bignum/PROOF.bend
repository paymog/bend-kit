import Base
import ./LAWS.bend as Laws
import ./division-proof.bend as Div

def Laws.add_carry():
  {==}

def Laws.subtract_inverse():
  {==}

def Laws.signed_product():
  {==}

def Laws.divide_negative():
  {==}

def Laws.divide_by_numeric_zero(a,b,canonical):
  Div.numeric.guard(a,b,10000n,{==},canonical)

def Laws.division_result_signs(sa,sb,a,b):
  Div.sign(sa,sb,a,b)

def Laws.power():
  {==}

def Laws.gcd_sign():
  {==}

def Laws.limb_roundtrip():
  {==}

def Laws.negative_roundtrip():
  {==}

def Laws.decimal_parse_exponent():
  {==}

def Laws.decimal_show_cents():
  {==}

def Laws.decimal_add_scale():
  {==}

def Laws.decimal_inexact_division():
  {==}

def Laws.decimal_exact_division():
  {==}

def Laws.rational_reduce():
  {==}

def Laws.rational_sum():
  {==}

def Laws.rational_decimal_roundtrip():
  {==}

def Laws.rational_repeating():
  {==}

def Laws.integer_order():
  {==}

def Laws.integer_modpower():
  {==}

def Laws.decimal_subtract():
  {==}

def Laws.decimal_multiply():
  {==}

def Laws.decimal_order():
  {==}

def Laws.decimal_normalize():
  {==}

def Laws.decimal_rescale_exact():
  {==}

def Laws.decimal_rescale_inexact():
  {==}

def Laws.decimal_fraction():
  {==}

def Laws.rational_negative():
  {==}

def Laws.rational_subtract():
  {==}

def Laws.rational_multiply():
  {==}

def Laws.rational_divide():
  {==}

def Laws.rational_divide_zero():
  {==}

def Laws.rational_order():
  {==}

def Laws.rational_exact_decimal():
  {==}
