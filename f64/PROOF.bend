import Base
import ./f64.bend as F
import ./LAWS.bend as Laws
import ./trunc-proof.bend as Trunc
import ./trunc-direction-proof.bend as Direction
import ./trunc-integral-proof.bend as Integral
import ./floor-ceil-proof.bend as FloorCeil
import ./decimal-read-show-reader-proof.bend as ReadShow
import ./div-proof.bend as Div
import ./mul-round-proof.bend as Mul
import ./add-headline-proof.bend as Add
import ./sqrt-round-proof.bend as Sqrt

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

def Laws.div_correctly_rounded(a,b):
  Div.theorem(a,b)

def Laws.read_show(x, nn):
  ReadShow.exact(x, nn)

def Laws.sqrt_rounds_to_nearest_even(a):
  Sqrt.exact(a)
