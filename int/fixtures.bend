# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./int.bend as Int

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def u8(x: U32) -> Int.U8:
  Int.U8.from_u32(x)

def n64(x: U32) -> Int.I64:
  Int.I64.neg(Int.I64.from_u32(x))

def show.t1(v: Int.I32) -> String:
  match v:
    case Int.I32{x0}:
      "I32{" ++ U32.show(x0) ++ "}"

def show.t2(v: Int.I64) -> String:
  Int.I64.show(v)

def show.t3(v: Int.U16) -> String:
  match v:
    case Int.U16{x0}:
      "U16{" ++ U32.show(x0) ++ "}"

def show.t4(v: Int.U8) -> String:
  match v:
    case Int.U8{x0}:
      "U8{" ++ U32.show(x0) ++ "}"

def show.t5(v: Int.U64) -> String:
  Int.U64.show(v)

def show.t6(m: Maybe<&2, Int.U8>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t4(x) ++ "}"

def show.t7(m: Maybe<&2, Int.U16>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t3(x) ++ "}"

def show.t8(m: Maybe<&2, Int.U64>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t5(x) ++ "}"

def show.t9(m: Maybe<&2, Int.I32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t1(x) ++ "}"

def show.t10(m: Maybe<&2, Int.I64>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def show.t11(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ U32.show(x) ++ "}"

def run() -> IO(Unit):
  do IO<Unit>:
    # Decimal text.
    fx("u8_read_max", show.t6(Int.U8.read("255")), show.t6(Some{Int.U8.MAX()}))
    fx("u8_read_over", show.t6(Int.U8.read("256")), show.t6(None{}))
    fx("u16_read_bad", show.t7(Int.U16.read("12a")), show.t7(None{}))
    fx("u16_read_empty", show.t7(Int.U16.read("")), show.t7(None{}))
    fx("u64_read_max", show.t8(Int.U64.read("18446744073709551615")), show.t8(Some{Int.U64.MAX()}))
    fx("u64_read_over", show.t8(Int.U64.read("18446744073709551616")), show.t8(None{}))
    fx("u64_read_neg", show.t8(Int.U64.read("-1")), show.t8(None{}))
    fx("i32_read_min", show.t9(Int.I32.read("-2147483648")), show.t9(Some{Int.I32.MIN()}))
    fx("i32_read_under", show.t9(Int.I32.read("-2147483649")), show.t9(None{}))
    fx("i32_read_over", show.t9(Int.I32.read("2147483648")), show.t9(None{}))
    fx("i32_read_dash", show.t9(Int.I32.read("-")), show.t9(None{}))
    fx("i64_read_max", show.t10(Int.I64.read("9223372036854775807")), show.t10(Some{Int.I64.MAX()}))
    fx("i64_read_neg", show.t10(Int.I64.read("-42")), show.t10(Some{n64(42)}))
    # Radix text: either case in, and an optional sign.
    fx("u8_read_hex_upper", show.t6(Int.U8.read_radix(16, "FF")), show.t6(Some{Int.U8.MAX()}))
    fx("u8_read_plus", show.t6(Int.U8.read_radix(10, "+7")), show.t6(Some{u8(7)}))
    fx("u8_read_minus", show.t6(Int.U8.read_radix(10, "-0")), show.t6(None{}))
    fx("u8_read_bad_radix", show.t6(Int.U8.read_radix(37, "1")), show.t6(None{}))
    fx("u8_read_digit_over_radix", show.t6(Int.U8.read_radix(2, "102")), show.t6(None{}))
    fx("u32_read_hex_over", show.t11(Int.U32.read_radix(16, "100000000")), show.t11(None{}))
    fx("i32_read_hex_min", show.t9(Int.I32.read_radix(16, "-80000000")), show.t9(Some{Int.I32.MIN()}))
    fx("i32_read_hex_under", show.t9(Int.I32.read_radix(16, "-80000001")), show.t9(None{}))
    fx("i32_read_hex_over", show.t9(Int.I32.read_radix(16, "80000000")), show.t9(None{}))
    fx("u64_read_b36_over", show.t8(Int.U64.read_radix(36, "3w5e11264sgsg")), show.t8(None{}))
    fx("i64_read_bin_sign", show.t10(Int.I64.read_radix(2, "-101")), show.t10(Some{n64(5)}))
    # The halves of a U64.
    fx("u64_to_nat_high", Nat.show(Int.U64.to_nat(Int.U64{Int.W64{3, 5}})), "12884901893")
    IO.print("PASS 25 fixtures")
