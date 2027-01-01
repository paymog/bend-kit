# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./bigint.bend as Big
import ./decimal.bend as Dec
import ./rational.bend as Rat

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def show.cmp(c: Cmp) -> String:
  match c:
    case LT{}:
      "LT"
    case EQ{}:
      "EQ"
    case GT{}:
      "GT"

def show.t2.go(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      U32.show(h) ++ " " ++ show.t2.go(t)

def show.t2(xs: List<&2, U32>) -> String:
  "[" ++ show.t2.go(xs)

def show.t1(v: Big.BigInt) -> String:
  match v:
    case Big.BigInt{x0, x1}:
      "BigInt{" ++ Bool.show(x0) ++ ", " ++ show.t2(x1) ++ "}"

def show.t4(v: Dec.Decimal) -> String:
  match v:
    case Dec.Decimal{x0, x1}:
      "Decimal{" ++ show.t1(x0) ++ ", " ++ Nat.show(x1) ++ "}"

def show.t3(m: Maybe<&2, Dec.Decimal>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t4(x) ++ "}"

def show.t6(v: Rat.Rational) -> String:
  match v:
    case Rat.Rational{x0, x1}:
      "Rational{" ++ show.t1(x0) ++ ", " ++ show.t1(x1) ++ "}"

def show.t5(m: Maybe<&2, Rat.Rational>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t6(x) ++ "}"

def show.t7(m: Maybe<&2, Big.BigInt>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t1(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("power", show.t1(Big.BigInt.pow(Big.BigInt.from_u32(3), 5n)), show.t1(Big.BigInt.from_u32(243)))
    fx("gcd_sign", show.t1(Big.BigInt.gcd(Big.BigInt.neg(Big.BigInt.from_u32(54)), Big.BigInt.from_u32(24))), show.t1(Big.BigInt.from_u32(6)))
    fx("decimal_parse_exponent", show.t3(Dec.Decimal.read("12.50e-2")), show.t3(Some{Dec.Decimal{Big.BigInt.from_u32(1250), 4n}}))
    fx("decimal_add_scale", show.t4(Dec.Decimal.add(Dec.Decimal{Big.BigInt.from_u32(125), 2n}, Dec.Decimal{Big.BigInt.from_u32(5), 1n})), show.t4(Dec.Decimal{Big.BigInt.from_u32(175), 2n}))
    fx("decimal_inexact_division", show.t3(Dec.Decimal.div_exact(Dec.Decimal{Big.BigInt.one(), 0n}, Dec.Decimal{Big.BigInt.from_u32(3), 0n})), show.t3(None{}))
    fx("decimal_exact_division", show.t3(Dec.Decimal.div_exact(Dec.Decimal{Big.BigInt.one(), 0n}, Dec.Decimal{Big.BigInt.from_u32(8), 0n})), show.t3(Some{Dec.Decimal{Big.BigInt.from_u32(125), 3n}}))
    fx("rational_reduce", show.t5(Rat.Rational.make(Big.BigInt.from_u32(2), Big.BigInt.from_u32(4))), show.t5(Some{Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(2)}}))
    fx("rational_sum", show.t6(Rat.Rational.add(Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(2)}, Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(3)})), show.t6(Rat.Rational{Big.BigInt.from_u32(5), Big.BigInt.from_u32(6)}))
    fx("rational_repeating", show.t3(Rat.Rational.to_decimal(Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(3)})), show.t3(None{}))
    fx("integer_order", show.cmp(Big.BigInt.cmp(Big.BigInt.neg(Big.BigInt.one()), Big.BigInt.zero())), show.cmp(LT{}))
    fx("integer_modpower", show.t7(Big.BigInt.modpow(Big.BigInt.from_u32(4), Big.BigInt.from_u32(13), Big.BigInt.from_u32(497))), show.t7(Some{Big.BigInt.from_u32(445)}))
    fx("decimal_subtract", show.t4(Dec.Decimal.sub(Dec.Decimal{Big.BigInt.one(), 1n}, Dec.Decimal{Big.BigInt.from_u32(30), 2n})), show.t4(Dec.Decimal{Big.BigInt.neg(Big.BigInt.from_u32(20)), 2n}))
    fx("decimal_multiply", show.t4(Dec.Decimal.mul(Dec.Decimal{Big.BigInt.from_u32(15), 1n}, Dec.Decimal{Big.BigInt.from_u32(2), 1n})), show.t4(Dec.Decimal{Big.BigInt.from_u32(30), 2n}))
    fx("decimal_order", show.cmp(Dec.Decimal.cmp(Dec.Decimal{Big.BigInt.from_u32(150), 2n}, Dec.Decimal{Big.BigInt.from_u32(15), 1n})), show.cmp(EQ{}))
    fx("decimal_normalize", show.t4(Dec.Decimal.normalize(Dec.Decimal{Big.BigInt.from_u32(1500), 3n})), show.t4(Dec.Decimal{Big.BigInt.from_u32(15), 1n}))
    fx("decimal_rescale_exact", show.t3(Dec.Decimal.rescale(Dec.Decimal{Big.BigInt.from_u32(15), 1n}, 2n)), show.t3(Some{Dec.Decimal{Big.BigInt.from_u32(150), 2n}}))
    fx("decimal_rescale_inexact", show.t3(Dec.Decimal.rescale(Dec.Decimal{Big.BigInt.from_u32(125), 2n}, 1n)), show.t3(None{}))
    fx("decimal_fraction", show.t3(Dec.Decimal.from_fraction(Big.BigInt.one(), Big.BigInt.from_u32(4))), show.t3(Some{Dec.Decimal{Big.BigInt.from_u32(25), 2n}}))
    fx("rational_negative", show.t6(Rat.Rational.neg(Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(2)})), show.t6(Rat.Rational{Big.BigInt.neg(Big.BigInt.one()), Big.BigInt.from_u32(2)}))
    fx("rational_subtract", show.t6(Rat.Rational.sub(Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(2)}, Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(3)})), show.t6(Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(6)}))
    fx("rational_multiply", show.t6(Rat.Rational.mul(Rat.Rational{Big.BigInt.from_u32(2), Big.BigInt.from_u32(3)}, Rat.Rational{Big.BigInt.from_u32(3), Big.BigInt.from_u32(4)})), show.t6(Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(2)}))
    fx("rational_divide", show.t5(Rat.Rational.div(Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(2)}, Rat.Rational{Big.BigInt.from_u32(3), Big.BigInt.from_u32(4)})), show.t5(Some{Rat.Rational{Big.BigInt.from_u32(2), Big.BigInt.from_u32(3)}}))
    fx("rational_divide_zero", show.t5(Rat.Rational.div(Rat.Rational.from_bigint(Big.BigInt.one()), Rat.Rational.from_bigint(Big.BigInt.zero()))), show.t5(None{}))
    fx("rational_order", show.cmp(Rat.Rational.cmp(Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(3)}, Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(2)})), show.cmp(LT{}))
    fx("rational_exact_decimal", show.t3(Rat.Rational.to_decimal(Rat.Rational{Big.BigInt.one(), Big.BigInt.from_u32(8)})), show.t3(Some{Dec.Decimal{Big.BigInt.from_u32(125), 3n}}))

def accepted(+a: List<&2,U32>, +b: List<&2,U32>, pair: List<&2,U32> & List<&2,U32>) -> String:
  (q,r) = pair
  Bool.show(Big.Mag.accept(a,b,q,Big.Mag.norm(r)))

def trial(+a: List<&2,U32>, +b: List<&2,U32>) -> String:
  accepted(a,b,Big.Mag.candidate(a,b,Big.Mag.len(b),Big.Mag.top(b)))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    fx("trial_add_back", trial([1234,0,0,0,5000],[9999,5000]), Bool.show(True{}))
    fx("trial_max_digit", trial([9999,9999,9999,9999,9999],[0,9999]), Bool.show(True{}))
    fx("trial_equal_tops", trial([17,4,3,2,8000],[2,8000]), Bool.show(True{}))
    fx("trial_one_limb", trial([1,2,3,4,5],[6001]), Bool.show(True{}))
    fx("trial_smaller", trial([1,2,3,4,5000],[2,2,3,4,5000]), Bool.show(True{}))
    fx("trial_zero_rejected", Bool.show(Big.Mag.fits(5n,0n)), Bool.show(False{}))
    IO.print("PASS 31 fixtures")
