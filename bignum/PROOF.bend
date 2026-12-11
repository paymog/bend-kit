import Base
import ./LAWS.bend as Laws
import ./division-proof.bend as Div
import ./signed-div-proof.bend as Reconstruction
import ./add-default-proof.bend as Add
import ./signed-add-proof.bend as Signed
import ./signed-mul-proof.bend as Product
import ./mul-capacity-proof.bend as Capacity
import ./order-proof.bend as Order
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def Laws.add_agrees_with_int(a,b,ca,cb):
  Signed.add(U32.to_nat(10000),L.pow2(32n),{==},{==},Add.default_fit(),{==},a,b,ca,cb)

def Laws.sub_agrees_with_int(a,b,ca,cb):
  Signed.sub(U32.to_nat(10000),L.pow2(32n),{==},{==},Add.default_fit(),{==},a,b,ca,cb)

def Laws.compare_magnitudes(a,b,dx,dy,tx,ty):
  Order.compare(10000,U32.to_nat(10000),{==},{==},a,b,dx,dy,tx,ty)

def Laws.mul_agrees_with_int(a,b,ca,cb):
  Product.mul(U32.to_nat(10000),L.pow2(32n),Capacity.default(),a,b,ca,cb)

def Laws.division_reconstructs(a,b,ca,cb):
  Reconstruction.prove(U32.to_nat(10000),L.pow2(32n),U32.to_nat(9999),5000n,Capacity.default(),{==},{==},{==},{==},a,b,ca,cb)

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
