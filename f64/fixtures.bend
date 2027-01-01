# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./f64.bend as F

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def one() -> F.F64:
  F.F64.one()

def bits(hi: U32, lo: U32) -> F.F64:
  F.F64{hi, lo}

def show.t2(v: F.F64) -> String:
  match v:
    case F.F64{x0, x1}:
      "F64{" ++ U32.show(x0) ++ ", " ++ U32.show(x1) ++ "}"

def show.t1(m: Maybe<&2, F.F64>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def show.t3(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ U32.show(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("eq_signed_zero", Bool.show(F.F64.is_eq(bits(2147483648, 0), F.F64.zero())), Bool.show(True{}))
    fx("nan_not_eq", Bool.show(F.F64.is_eq(F.F64.nan(), F.F64.nan())), Bool.show(False{}))
    fx("lt_sign", Bool.show(F.F64.is_lt(F.F64.neg(one()), one())), Bool.show(True{}))
    # 2^53 + 1 is a tie. 2^53 is even, so it wins.
    fx("read_tie", show.t1(F.F64.read("9007199254740993")), show.t1(Some{bits(1128267776, 0)}))
    fx("read_neg_exp", show.t1(F.F64.read("-2.5E-3")), show.t1(Some{bits(3211033313, 1202590843)}))
    fx("read_overflow", show.t1(F.F64.read("1.7976931348623159e308")), show.t1(Some{F.F64.inf()}))
    fx("read_inf", show.t1(F.F64.read("-Infinity")), show.t1(Some{F.F64.neg(F.F64.inf())}))
    fx("read_no_digits", show.t1(F.F64.read(".e5")), show.t1(None{}))
    fx("read_no_exp_digits", show.t1(F.F64.read("1e+")), show.t1(None{}))
    fx("to_u32_max", show.t3(F.F64.to_u32(bits(1106247679, 4292870144))), show.t3(Some{4294967295}))
    fx("to_u32_overflow", show.t3(F.F64.to_u32(bits(1106247680, 0))), show.t3(None{}))
    fx("to_u32_neg_half", show.t3(F.F64.to_u32(bits(3219128320, 0))), show.t3(Some{0}))
    fx("to_u32_neg_one", show.t3(F.F64.to_u32(bits(3220176896, 0))), show.t3(None{}))
    fx("to_u32_nan", show.t3(F.F64.to_u32(bits(2146959360, 0))), show.t3(None{}))
    fx("to_u32_inf", show.t3(F.F64.to_u32(bits(2146435072, 0))), show.t3(None{}))
    fx("to_u32_neg_inf", show.t3(F.F64.to_u32(bits(4293918720, 0))), show.t3(None{}))
    fx("to_u32_fraction", show.t3(F.F64.to_u32(bits(1074213683, 858993459))), show.t3(Some{2}))
    fx("to_u32_word_boundary", show.t3(F.F64.to_u32(bits(1093664768, 3221225472))), show.t3(Some{1048576}))
    fx("to_u32_subnormal", show.t3(F.F64.to_u32(bits(2147483648, 1))), show.t3(Some{0}))

def run() -> IO(Unit):
  +half = bits(1017118720, 0)
  +tiny = bits(0, 1)
  +max = bits(2146435071, 4294967295)
  +neg = bits(2147483648, 0)
  do IO<Unit>:
    run.part0()
    fx("round_each_add", show.t2(F.Parts.finish(F.Parts.add(F.Parts.add(F.F64.parts(one()), half), half))), show.t2(one()))
    fx("odd_tie", show.t2(F.Parts.finish(F.Parts.add(F.F64.parts(one()), bits(1072693248, 3)))), show.t2(bits(1073741824, 2)))
    fx("subnormal_carry", show.t2(F.Parts.finish(F.Parts.add(F.F64.parts(bits(1048575, 4294967295)), tiny))), show.t2(bits(1048576, 0)))
    fx("negative_zero", show.t2(F.Parts.finish(F.Parts.add(F.F64.parts(neg), neg))), show.t2(neg))
    fx("overflow", show.t2(F.Parts.finish(F.Parts.add(F.F64.parts(max), max))), show.t2(F.F64.inf()))
    fx("opposite_infinities", show.t2(F.Parts.finish(F.Parts.add(F.F64.parts(F.F64.inf()), F.F64.neg(F.F64.inf())))), show.t2(F.F64.nan()))
    IO.print("PASS 25 fixtures")
