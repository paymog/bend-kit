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

def u16(x: U32) -> Int.U16:
  Int.U16.from_u32(x)

def u64(x: U32) -> Int.U64:
  Int.U64.from_u32(x)

def i32(x: U32) -> Int.I32:
  Int.I32.from_u32(x)

def n32(x: U32) -> Int.I32:
  Int.I32.neg(Int.I32.from_u32(x))

def i64(x: U32) -> Int.I64:
  Int.I64.from_u32(x)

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

def show.t12(m: Maybe<&2, Nat>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ Nat.show(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # Sign edges: -MIN and |MIN| wrap to MIN.
    fx("i32_neg_min", show.t1(Int.I32.neg(Int.I32.MIN())), show.t1(Int.I32.MIN()))
    fx("i64_abs_min", show.t2(Int.I64.abs(Int.I64.MIN())), show.t2(Int.I64.MIN()))
    fx("i64_abs_neg", show.t2(Int.I64.abs(n64(5))), show.t2(i64(5)))
    # Bit operations and shifts.
    fx("u16_and", show.t3(Int.U16.and(u16(65280), u16(4080))), show.t3(u16(3840)))
    fx("u16_or", show.t3(Int.U16.or(u16(65280), u16(4080))), show.t3(u16(65520)))
    fx("u8_xor", show.t4(Int.U8.xor(u8(255), u8(15))), show.t4(u8(240)))
    fx("u64_not", show.t5(Int.U64.not(Int.U64.MIN())), show.t5(Int.U64.MAX()))
    fx("i32_not", show.t1(Int.I32.not(i32(0))), show.t1(n32(1)))
    fx("u8_shl", show.t4(Int.U8.shl(u8(1), 7n)), show.t4(u8(128)))
    fx("u8_shl_out", show.t4(Int.U8.shl(u8(1), 8n)), show.t4(u8(0)))
    fx("u64_shr", show.t5(Int.U64.shr(Int.U64.MAX(), 63n)), show.t5(u64(1)))
    fx("i64_shr_sign", show.t2(Int.I64.shr(Int.I64.MIN(), 63n)), show.t2(n64(1)))
    fx("i32_shr_neg", show.t1(Int.I32.shr(n32(8), 1n)), show.t1(n32(4)))
    fx("i32_shr_pos", show.t1(Int.I32.shr(Int.I32.MAX(), 30n)), show.t1(i32(1)))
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
    # Conversions: narrowing truncates, signed widening sign-extends.
    fx("u8_from_u32_wraps", show.t4(Int.U8.from_u32(256)), show.t4(u8(0)))
    fx("u64_to_u32_truncates", U32.show(Int.U64.to_u32(Int.U64.MAX())), U32.show(4294967295))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    fx("i32_to_u32_neg", U32.show(Int.I32.to_u32(n32(1))), U32.show(4294967295))
    fx("i64_to_u32_neg", U32.show(Int.I64.to_u32(n64(1))), U32.show(4294967295))
    fx("u8_from_nat_wraps", show.t4(Int.U8.from_nat(257n)), show.t4(u8(1)))
    fx("i32_to_nat_neg", show.t12(Int.I32.to_nat(n32(1))), show.t12(None{}))
    fx("i64_from_i32_neg", show.t2(Int.I64.from_i32(n32(5))), show.t2(n64(5)))
    fx("i64_from_i32_max", show.t2(Int.I64.from_i32(Int.I32.MAX())), show.t2(i64(2147483647)))
    fx("u64_from_nat_high", show.t5(Int.U64.from_nat((4294967295n + 6n : Nat))), "4294967301")
    fx("u64_to_nat_high", Nat.show(Int.U64.to_nat(Int.U64{Int.W64{3, 5}})), "12884901893")
    # Shifts that cross the 32-bit halves.
    fx("u64_shl_31", show.t5(Int.U64.shl(u64(3), 31n)), "6442450944")
    fx("u64_shl_32", show.t5(Int.U64.shl(u64(3), 32n)), "12884901888")
    fx("u64_shl_33", show.t5(Int.U64.shl(u64(3), 33n)), "25769803776")
    fx("u64_shl_64", show.t5(Int.U64.shl(Int.U64.MAX(), 64n)), "0")
    fx("u64_shr_31", show.t5(Int.U64.shr(Int.U64{Int.W64{3, 0}}, 31n)), "6")
    fx("i64_shr_33", show.t2(Int.I64.shr(Int.I64{Int.W64{4294967292, 0}}, 33n)), "-2")
    fx("i64_to_nat_neg", show.t12(Int.I64.to_nat(Int.I64.MIN())), show.t12(None{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    IO.print("PASS 55 fixtures")
