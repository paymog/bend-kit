import Base
import ./int.bend as Int
import ../lemmas/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Wrapping arithmetic returns the least nonnegative residue of the result.
law u64_add_nat:
  for +a: Int.U64
  for +b: Int.U64
  {Int.U64.to_nat(Int.U64.add(a, b)) ==
    Nat.mod(Nat.add(Int.U64.to_nat(a), Int.U64.to_nat(b)), Lemmas.pow2(64n)) : Nat}

law u64_mul_nat:
  for +a: Int.U64
  for +b: Int.U64
  {Int.U64.to_nat(Int.U64.mul(a, b)) ==
    Nat.mod(Nat.mul(Int.U64.to_nat(a), Int.U64.to_nat(b)), Lemmas.pow2(64n)) : Nat}

def wrap_sub(+a: Nat, +b: Nat, m: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(a, b), Nat.sub(Nat.add(a, m), b), Nat.sub(a, b))

law u64_sub_residue:
  for +a: Int.U64
  for +b: Int.U64
  {Int.U64.to_nat(Int.U64.sub(a, b)) ==
    wrap_sub(Int.U64.to_nat(a), Int.U64.to_nat(b), Lemmas.pow2(64n)) : Nat}

law u64_divmod_nat:
  for +a: Int.U64
  for +b: Int.U64
  {Int.U64.to_nat(Int.U64.div(a, b)) ==
    Nat.div(Int.U64.to_nat(a), Int.U64.to_nat(b)) : Nat} &
  {Int.U64.to_nat(Int.U64.mod(a, b)) ==
    Nat.mod(Int.U64.to_nat(a), Int.U64.to_nat(b)) : Nat}

law u8_divmod_nat:
  for +a: Int.U8
  for +b: Int.U8
  {Int.U8.to_nat(Int.U8.div(a, b)) ==
    Nat.div(Int.U8.to_nat(a), Int.U8.to_nat(b)) : Nat} &
  {Int.U8.to_nat(Int.U8.mod(a, b)) ==
    Nat.mod(Int.U8.to_nat(a), Int.U8.to_nat(b)) : Nat}

law u16_divmod_nat:
  for +a: Int.U16
  for +b: Int.U16
  {Int.U16.to_nat(Int.U16.div(a, b)) ==
    Nat.div(Int.U16.to_nat(a), Int.U16.to_nat(b)) : Nat} &
  {Int.U16.to_nat(Int.U16.mod(a, b)) ==
    Nat.mod(Int.U16.to_nat(a), Int.U16.to_nat(b)) : Nat}

# A checked operation answers None exactly when its exact result is out of range.
def checked_result(out: Bool, exact: Nat) -> Maybe<&2, Nat>:
  match out:
    case True{}:
      None{}
    case False{}:
      Some{exact}

def checked_nat(-T: Data, value: T -> Nat, result: Maybe<&2, T>) -> Maybe<&2, Nat>:
  match result:
    case None{}:
      None{}
    case Some{x}:
      Some{value(x)}

def checked_value(-T: Data, overflow: Bool, value: T) -> Maybe<&2, T>:
  match overflow:
    case True{}:
      None{}
    case False{}:
      Some{value}

# The three modes of an operation whose exact Nat result is exact and whose
# width holds values below limit: wrapping keeps the residue, checked reports
# overflow, and saturating clamps to limit - 1.
def narrow_ops(+exact: Nat, +limit: Nat, wrapped: Nat, checked: Maybe<&2, Nat>, saturated: Nat) -> Type:
  {wrapped == Nat.mod(exact, limit) : Nat} &
  {checked == checked_result(Bool.not(Nat.is_lt(exact, limit)), exact) : Maybe<&2, Nat>} &
  {saturated == Nat.min(exact, Nat.sub(limit, 1n)) : Nat}

# U64 addition reports or clamps precisely when the Nat sum reaches 2^64.
law u64_add_overflow_nat:
  for +a: Int.U64
  for +b: Int.U64
  {Int.U64.checked_add(a, b) ==
    checked_value(Int.U64, Bool.not(Nat.is_lt(Nat.add(Int.U64.to_nat(a), Int.U64.to_nat(b)), Lemmas.pow2(64n))),
      Int.U64.add(a, b)) : Maybe<&2, Int.U64>} &
  {Int.U64.saturating_add(a, b) ==
    Bool.pick(Int.U64, Bool.not(Nat.is_lt(Nat.add(Int.U64.to_nat(a), Int.U64.to_nat(b)), Lemmas.pow2(64n))),
      Int.U64.MAX(), Int.U64.add(a, b)) : Int.U64}

law u64_mul_overflow_nat:
  for +a: Int.U64
  for +b: Int.U64
  {Int.U64.checked_mul(a, b) ==
    checked_value(Int.U64, Bool.not(Nat.is_lt(Nat.mul(Int.U64.to_nat(a), Int.U64.to_nat(b)), Lemmas.pow2(64n))),
      Int.U64.mul(a, b)) : Maybe<&2, Int.U64>} &
  {Int.U64.saturating_mul(a, b) ==
    Bool.pick(Int.U64, Bool.not(Nat.is_lt(Nat.mul(Int.U64.to_nat(a), Int.U64.to_nat(b)), Lemmas.pow2(64n))),
      Int.U64.MAX(), Int.U64.mul(a, b)) : Int.U64}

law u64_checked_divmod_nat:
  for +a: Int.U64
  for +b: Int.U64
  {Int.U64.checked_div(a, b) ==
    checked_value(Int.U64, Nat.is_eq(Int.U64.to_nat(b), 0n), Int.U64.div(a, b)) : Maybe<&2, Int.U64>} &
  {Int.U64.checked_mod(a, b) ==
    checked_value(Int.U64, Nat.is_eq(Int.U64.to_nat(b), 0n), Int.U64.mod(a, b)) : Maybe<&2, Int.U64>}

law u8_checked_divmod_nat:
  for +a: Int.U8
  for +b: Int.U8
  {Int.U8.checked_div(a, b) ==
    checked_value(Int.U8, Nat.is_eq(Int.U8.to_nat(b), 0n), Int.U8.div(a, b)) : Maybe<&2, Int.U8>} &
  {Int.U8.checked_mod(a, b) ==
    checked_value(Int.U8, Nat.is_eq(Int.U8.to_nat(b), 0n), Int.U8.mod(a, b)) : Maybe<&2, Int.U8>}

law u16_checked_divmod_nat:
  for +a: Int.U16
  for +b: Int.U16
  {Int.U16.checked_div(a, b) ==
    checked_value(Int.U16, Nat.is_eq(Int.U16.to_nat(b), 0n), Int.U16.div(a, b)) : Maybe<&2, Int.U16>} &
  {Int.U16.checked_mod(a, b) ==
    checked_value(Int.U16, Nat.is_eq(Int.U16.to_nat(b), 0n), Int.U16.mod(a, b)) : Maybe<&2, Int.U16>}

law u64_sub_nat:
  for +a: Int.U64
  for +b: Int.U64
  {checked_nat(Int.U64, Int.U64.to_nat, Int.U64.checked_sub(a, b)) ==
    checked_result(Nat.is_lt(Int.U64.to_nat(a), Int.U64.to_nat(b)),
      Nat.sub(Int.U64.to_nat(a), Int.U64.to_nat(b))) : Maybe<&2, Nat>} &
  {Int.U64.to_nat(Int.U64.saturating_sub(a, b)) ==
    Nat.sub(Int.U64.to_nat(a), Int.U64.to_nat(b)) : Nat}

law u8_sub_nat:
  for +a: Int.U8
  for +b: Int.U8
  {checked_nat(Int.U8, Int.U8.to_nat, Int.U8.checked_sub(a, b)) ==
    checked_result(Nat.is_lt(Int.U8.to_nat(a), Int.U8.to_nat(b)),
      Nat.sub(Int.U8.to_nat(a), Int.U8.to_nat(b))) : Maybe<&2, Nat>} &
  {Int.U8.to_nat(Int.U8.saturating_sub(a, b)) ==
    Nat.sub(Int.U8.to_nat(a), Int.U8.to_nat(b)) : Nat}

law u16_sub_nat:
  for +a: Int.U16
  for +b: Int.U16
  {checked_nat(Int.U16, Int.U16.to_nat, Int.U16.checked_sub(a, b)) ==
    checked_result(Nat.is_lt(Int.U16.to_nat(a), Int.U16.to_nat(b)),
      Nat.sub(Int.U16.to_nat(a), Int.U16.to_nat(b))) : Maybe<&2, Nat>} &
  {Int.U16.to_nat(Int.U16.saturating_sub(a, b)) ==
    Nat.sub(Int.U16.to_nat(a), Int.U16.to_nat(b)) : Nat}

# I32 and I64 wrapping results are observed as unsigned two's-complement
# residues. Addition and multiplication commute with reduction to a residue.
def i32_residue(v: Int.I32) -> Nat:
  U32.to_nat(Int.I32.to_u32(v))

def i64_residue(v: Int.I64) -> Nat:
  match v:
    case Int.I64{w}:
      Word.to_nat(64n, w)

law i32_add_residue:
  for +a: Int.I32
  for +b: Int.I32
  {i32_residue(Int.I32.add(a, b)) ==
    Nat.mod(Nat.add(i32_residue(a), i32_residue(b)), Lemmas.pow2(32n)) : Nat}

law i32_mul_residue:
  for +a: Int.I32
  for +b: Int.I32
  {i32_residue(Int.I32.mul(a, b)) ==
    Nat.mod(Nat.mul(i32_residue(a), i32_residue(b)), Lemmas.pow2(32n)) : Nat}

law i64_add_residue:
  for +a: Int.I64
  for +b: Int.I64
  {i64_residue(Int.I64.add(a, b)) ==
    Nat.mod(Nat.add(i64_residue(a), i64_residue(b)), Lemmas.pow2(64n)) : Nat}

law i64_mul_residue:
  for +a: Int.I64
  for +b: Int.I64
  {i64_residue(Int.I64.mul(a, b)) ==
    Nat.mod(Nat.mul(i64_residue(a), i64_residue(b)), Lemmas.pow2(64n)) : Nat}

law i32_sub_residue:
  for +a: Int.I32
  for +b: Int.I32
  {i32_residue(Int.I32.sub(a, b)) ==
    wrap_sub(i32_residue(a), i32_residue(b), Lemmas.pow2(32n)) : Nat}

law i64_sub_residue:
  for +a: Int.I64
  for +b: Int.I64
  {i64_residue(Int.I64.sub(a, b)) ==
    wrap_sub(i64_residue(a), i64_residue(b), Lemmas.pow2(64n)) : Nat}

# The narrow wrappers' raw constructors accept a U32; their smart
# constructors and fixed-width operations use only the in-range payloads.
def u8_valid(a: Int.U8) -> Type:
  {U32.is_le(Int.U8.to_u32(a), 255) == True{} : Bool}

def u16_valid(a: Int.U16) -> Type:
  {U32.is_le(Int.U16.to_u32(a), 65535) == True{} : Bool}

law u8_wrap_closed:
  for +a: Int.U8
  for +b: Int.U8
  u8_valid(Int.U8.add(a, b)) & u8_valid(Int.U8.sub(a, b)) & u8_valid(Int.U8.mul(a, b))

law u16_wrap_closed:
  for +a: Int.U16
  for +b: Int.U16
  u16_valid(Int.U16.add(a, b)) & u16_valid(Int.U16.sub(a, b)) & u16_valid(Int.U16.mul(a, b))

# On valid operands, every U8 and U16 operation agrees with Nat: the exact
# sum or product in each mode, and the residue of the difference.
law u8_add_nat:
  for +a: Int.U8
  for +b: Int.U8
  for va: u8_valid(a)
  for vb: u8_valid(b)
  narrow_ops(Nat.add(Int.U8.to_nat(a), Int.U8.to_nat(b)), Lemmas.pow2(8n),
    Int.U8.to_nat(Int.U8.add(a, b)),
    checked_nat(Int.U8, Int.U8.to_nat, Int.U8.checked_add(a, b)),
    Int.U8.to_nat(Int.U8.saturating_add(a, b)))

law u8_mul_nat:
  for +a: Int.U8
  for +b: Int.U8
  for va: u8_valid(a)
  for vb: u8_valid(b)
  narrow_ops(Nat.mul(Int.U8.to_nat(a), Int.U8.to_nat(b)), Lemmas.pow2(8n),
    Int.U8.to_nat(Int.U8.mul(a, b)),
    checked_nat(Int.U8, Int.U8.to_nat, Int.U8.checked_mul(a, b)),
    Int.U8.to_nat(Int.U8.saturating_mul(a, b)))

law u16_add_nat:
  for +a: Int.U16
  for +b: Int.U16
  for va: u16_valid(a)
  for vb: u16_valid(b)
  narrow_ops(Nat.add(Int.U16.to_nat(a), Int.U16.to_nat(b)), Lemmas.pow2(16n),
    Int.U16.to_nat(Int.U16.add(a, b)),
    checked_nat(Int.U16, Int.U16.to_nat, Int.U16.checked_add(a, b)),
    Int.U16.to_nat(Int.U16.saturating_add(a, b)))

law u16_mul_nat:
  for +a: Int.U16
  for +b: Int.U16
  for va: u16_valid(a)
  for vb: u16_valid(b)
  narrow_ops(Nat.mul(Int.U16.to_nat(a), Int.U16.to_nat(b)), Lemmas.pow2(16n),
    Int.U16.to_nat(Int.U16.mul(a, b)),
    checked_nat(Int.U16, Int.U16.to_nat, Int.U16.checked_mul(a, b)),
    Int.U16.to_nat(Int.U16.saturating_mul(a, b)))

law u8_sub_residue:
  for +a: Int.U8
  for +b: Int.U8
  for va: u8_valid(a)
  for vb: u8_valid(b)
  {Int.U8.to_nat(Int.U8.sub(a, b)) ==
    wrap_sub(Int.U8.to_nat(a), Int.U8.to_nat(b), Lemmas.pow2(8n)) : Nat}

law u16_sub_residue:
  for +a: Int.U16
  for +b: Int.U16
  for va: u16_valid(a)
  for vb: u16_valid(b)
  {Int.U16.to_nat(Int.U16.sub(a, b)) ==
    wrap_sub(Int.U16.to_nat(a), Int.U16.to_nat(b), Lemmas.pow2(16n)) : Nat}

# Division, remainder and the saturating modes keep valid operands valid.
law u8_closed:
  for +a: Int.U8
  for +b: Int.U8
  for va: u8_valid(a)
  u8_valid(Int.U8.div(a, b)) & u8_valid(Int.U8.mod(a, b)) &
  u8_valid(Int.U8.saturating_add(a, b)) & u8_valid(Int.U8.saturating_sub(a, b)) &
  u8_valid(Int.U8.saturating_mul(a, b))

law u16_closed:
  for +a: Int.U16
  for +b: Int.U16
  for va: u16_valid(a)
  u16_valid(Int.U16.div(a, b)) & u16_valid(Int.U16.mod(a, b)) &
  u16_valid(Int.U16.saturating_add(a, b)) & u16_valid(Int.U16.saturating_sub(a, b)) &
  u16_valid(Int.U16.saturating_mul(a, b))

law u8_radix_inverse:
  for +r: U32
  for +a: Int.U8
  for lo: MNat.le(2n, U32.to_nat(r))
  for hi: MNat.le(U32.to_nat(r), 36n)
  for valid: u8_valid(a)
  {Int.U8.read_radix(r, Int.U8.show_radix(r, a)) == Some{a} : Maybe<&2, Int.U8>}

law u16_radix_inverse:
  for +r: U32
  for +a: Int.U16
  for lo: MNat.le(2n, U32.to_nat(r))
  for hi: MNat.le(U32.to_nat(r), 36n)
  for valid: u16_valid(a)
  {Int.U16.read_radix(r, Int.U16.show_radix(r, a)) == Some{a} : Maybe<&2, Int.U16>}

law u32_radix_inverse:
  for +r: U32
  for +a: U32
  for lo: MNat.le(2n, U32.to_nat(r))
  for hi: MNat.le(U32.to_nat(r), 36n)
  {Int.U32.read_radix(r, Int.U32.show_radix(r, a)) == Some{a} : Maybe<&2, U32>}

law u8_cmp_nat:
  for +a: Int.U8
  for +b: Int.U8
  {Int.U8.cmp(a, b) == Nat.cmp(Int.U8.to_nat(a), Int.U8.to_nat(b)) : Cmp}

law u16_cmp_nat:
  for +a: Int.U16
  for +b: Int.U16
  {Int.U16.cmp(a, b) == Nat.cmp(Int.U16.to_nat(a), Int.U16.to_nat(b)) : Cmp}

law u64_cmp_nat:
  for +a: Int.U64
  for +b: Int.U64
  {Int.U64.cmp(a, b) == Nat.cmp(Int.U64.to_nat(a), Int.U64.to_nat(b)) : Cmp}

# Translate two's-complement Z values by 2^(width-1) to compare in Nat.
# Lower bits have their ordinary weights; the sign bit contributes when clear.
def signed_rank(n: Nat, w: Word(1n+n)) -> Nat:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      1n
    case 0n WCon{True{}, WNil{}}:
      0n
    case 1n+p WCon{h, t}:
      Lemmas.bit(h, signed_rank(p, t))

def i32_rank(a: Int.I32) -> Nat:
  match a:
    case Int.I32{U32{w}}:
      signed_rank(31n, w)

def i64_rank(a: Int.I64) -> Nat:
  match a:
    case Int.I64{w}:
      signed_rank(63n, w)

law i32_cmp_int:
  for +a: Int.I32
  for +b: Int.I32
  {Int.I32.cmp(a, b) == Nat.cmp(i32_rank(a), i32_rank(b)) : Cmp}

law i64_cmp_int:
  for +a: Int.I64
  for +b: Int.I64
  {Int.I64.cmp(a, b) == Nat.cmp(i64_rank(a), i64_rank(b)) : Cmp}

# An exact signed result whose rank (value + h, h = 2^(width-1)) is p - q is
# out of range when p < q (below MIN) or p - q >= 2h (above MAX). Checked ops
# answer None exactly then; saturating ops answer MIN below, MAX above, and
# the wrapping result in range.
def signed_out(+p: Nat, +q: Nat, +h: Nat) -> Bool:
  Bool.or(Nat.is_lt(p, q), Bool.not(Nat.is_lt(Nat.sub(p, q), Nat.double(h))))

def saturated(-T: Data, out: Bool, below: Bool, lo: T, hi: T, v: T) -> T:
  Bool.pick(T, out, Bool.pick(T, below, lo, hi), v)

law i32_add_overflow_int:
  for +a: Int.I32
  for +b: Int.I32
  {Int.I32.checked_add(a, b) ==
    checked_value(Int.I32, signed_out(Nat.add(i32_rank(a), i32_rank(b)), Lemmas.pow2(31n), Lemmas.pow2(31n)),
      Int.I32.add(a, b)) : Maybe<&2, Int.I32>} &
  {Int.I32.saturating_add(a, b) ==
    saturated(Int.I32, signed_out(Nat.add(i32_rank(a), i32_rank(b)), Lemmas.pow2(31n), Lemmas.pow2(31n)),
      Nat.is_lt(Nat.add(i32_rank(a), i32_rank(b)), Lemmas.pow2(31n)),
      Int.I32.MIN(), Int.I32.MAX(), Int.I32.add(a, b)) : Int.I32}

law i32_sub_overflow_int:
  for +a: Int.I32
  for +b: Int.I32
  {Int.I32.checked_sub(a, b) ==
    checked_value(Int.I32, signed_out(Nat.add(i32_rank(a), Lemmas.pow2(31n)), i32_rank(b), Lemmas.pow2(31n)),
      Int.I32.sub(a, b)) : Maybe<&2, Int.I32>} &
  {Int.I32.saturating_sub(a, b) ==
    saturated(Int.I32, signed_out(Nat.add(i32_rank(a), Lemmas.pow2(31n)), i32_rank(b), Lemmas.pow2(31n)),
      Nat.is_lt(Nat.add(i32_rank(a), Lemmas.pow2(31n)), i32_rank(b)),
      Int.I32.MIN(), Int.I32.MAX(), Int.I32.sub(a, b)) : Int.I32}

law i64_add_overflow_int:
  for +a: Int.I64
  for +b: Int.I64
  {Int.I64.checked_add(a, b) ==
    checked_value(Int.I64, signed_out(Nat.add(i64_rank(a), i64_rank(b)), Lemmas.pow2(63n), Lemmas.pow2(63n)),
      Int.I64.add(a, b)) : Maybe<&2, Int.I64>} &
  {Int.I64.saturating_add(a, b) ==
    saturated(Int.I64, signed_out(Nat.add(i64_rank(a), i64_rank(b)), Lemmas.pow2(63n), Lemmas.pow2(63n)),
      Nat.is_lt(Nat.add(i64_rank(a), i64_rank(b)), Lemmas.pow2(63n)),
      Int.I64.MIN(), Int.I64.MAX(), Int.I64.add(a, b)) : Int.I64}

law i64_sub_overflow_int:
  for +a: Int.I64
  for +b: Int.I64
  {Int.I64.checked_sub(a, b) ==
    checked_value(Int.I64, signed_out(Nat.add(i64_rank(a), Lemmas.pow2(63n)), i64_rank(b), Lemmas.pow2(63n)),
      Int.I64.sub(a, b)) : Maybe<&2, Int.I64>} &
  {Int.I64.saturating_sub(a, b) ==
    saturated(Int.I64, signed_out(Nat.add(i64_rank(a), Lemmas.pow2(63n)), i64_rank(b), Lemmas.pow2(63n)),
      Nat.is_lt(Nat.add(i64_rank(a), Lemmas.pow2(63n)), i64_rank(b)),
      Int.I64.MIN(), Int.I64.MAX(), Int.I64.sub(a, b)) : Int.I64}

# A value of rank r is negative when r < h and has magnitude |r - h|. The
# value of sign neg and magnitude m has rank h - m or h + m, and lies in range
# when m <= h if negative and m < h otherwise.
def mag(+r: Nat, +h: Nat) -> Nat:
  Nat.add(Nat.sub(r, h), Nat.sub(h, r))

def mag_rank(neg: Bool, +m: Nat, +h: Nat) -> Nat:
  Bool.pick(Nat, neg, Nat.sub(h, m), Nat.add(h, m))

def mag_out(neg: Bool, +m: Nat, +h: Nat) -> Bool:
  Bool.pick(Bool, neg, Nat.is_lt(h, m), Nat.is_le(h, m))

# Division truncates toward zero: the quotient has magnitude |a| / |b| and the
# sign of a xor b, the remainder magnitude |a| % |b| and the sign of a, both
# reduced into range (only MIN / -1 wraps). x / 0 is 0 and x % 0 is x.
def quot_rank(+ra: Nat, +rb: Nat, +h: Nat) -> Nat:
  Nat.mod(mag_rank(Bool.xor(Nat.is_lt(ra, h), Nat.is_lt(rb, h)), Nat.div(mag(ra, h), mag(rb, h)), h), Nat.double(h))

def rem_rank(+ra: Nat, +rb: Nat, +h: Nat) -> Nat:
  Nat.mod(mag_rank(Nat.is_lt(ra, h), Nat.mod(mag(ra, h), mag(rb, h)), h), Nat.double(h))

# Checked division and remainder fail on a zero divisor and when the exact
# quotient is out of range.
def div_out(+ra: Nat, +rb: Nat, +h: Nat) -> Bool:
  Bool.or(Nat.is_eq(mag(rb, h), 0n),
    mag_out(Bool.xor(Nat.is_lt(ra, h), Nat.is_lt(rb, h)), Nat.div(mag(ra, h), mag(rb, h)), h))

def mul_out(+ra: Nat, +rb: Nat, +h: Nat) -> Bool:
  mag_out(Bool.xor(Nat.is_lt(ra, h), Nat.is_lt(rb, h)), Nat.mul(mag(ra, h), mag(rb, h)), h)

law i32_divmod_int:
  for +a: Int.I32
  for +b: Int.I32
  {i32_rank(Int.I32.div(a, b)) == quot_rank(i32_rank(a), i32_rank(b), Lemmas.pow2(31n)) : Nat} &
  {i32_rank(Int.I32.mod(a, b)) == rem_rank(i32_rank(a), i32_rank(b), Lemmas.pow2(31n)) : Nat}

law i64_divmod_int:
  for +a: Int.I64
  for +b: Int.I64
  {i64_rank(Int.I64.div(a, b)) == quot_rank(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)) : Nat} &
  {i64_rank(Int.I64.mod(a, b)) == rem_rank(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)) : Nat}

law i32_checked_divmod_int:
  for +a: Int.I32
  for +b: Int.I32
  {Int.I32.checked_div(a, b) ==
    checked_value(Int.I32, div_out(i32_rank(a), i32_rank(b), Lemmas.pow2(31n)), Int.I32.div(a, b)) : Maybe<&2, Int.I32>} &
  {Int.I32.checked_mod(a, b) ==
    checked_value(Int.I32, div_out(i32_rank(a), i32_rank(b), Lemmas.pow2(31n)), Int.I32.mod(a, b)) : Maybe<&2, Int.I32>}

law i64_checked_divmod_int:
  for +a: Int.I64
  for +b: Int.I64
  {Int.I64.checked_div(a, b) ==
    checked_value(Int.I64, div_out(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)), Int.I64.div(a, b)) : Maybe<&2, Int.I64>} &
  {Int.I64.checked_mod(a, b) ==
    checked_value(Int.I64, div_out(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)), Int.I64.mod(a, b)) : Maybe<&2, Int.I64>}

law i32_mul_overflow_int:
  for +a: Int.I32
  for +b: Int.I32
  {Int.I32.checked_mul(a, b) ==
    checked_value(Int.I32, mul_out(i32_rank(a), i32_rank(b), Lemmas.pow2(31n)), Int.I32.mul(a, b)) : Maybe<&2, Int.I32>} &
  {Int.I32.saturating_mul(a, b) ==
    saturated(Int.I32, mul_out(i32_rank(a), i32_rank(b), Lemmas.pow2(31n)),
      Bool.xor(Nat.is_lt(i32_rank(a), Lemmas.pow2(31n)), Nat.is_lt(i32_rank(b), Lemmas.pow2(31n))),
      Int.I32.MIN(), Int.I32.MAX(), Int.I32.mul(a, b)) : Int.I32}

law i64_mul_overflow_int:
  for +a: Int.I64
  for +b: Int.I64
  {Int.I64.checked_mul(a, b) ==
    checked_value(Int.I64, mul_out(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)), Int.I64.mul(a, b)) : Maybe<&2, Int.I64>} &
  {Int.I64.saturating_mul(a, b) ==
    saturated(Int.I64, mul_out(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)),
      Bool.xor(Nat.is_lt(i64_rank(a), Lemmas.pow2(63n)), Nat.is_lt(i64_rank(b), Lemmas.pow2(63n))),
      Int.I64.MIN(), Int.I64.MAX(), Int.I64.mul(a, b)) : Int.I64}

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

# MAX + 1 in each mode: wrapping goes to MIN, checked fails, saturating stays.
law i32_add_checked:
  {Int.I32.checked_add(Int.I32.MAX(), i32(1)) == None{} : Maybe<&2, Int.I32>}

law i32_add_checked_neg:
  {Int.I32.checked_add(n32(1), i32(1)) == Some{i32(0)} : Maybe<&2, Int.I32>}

law i32_add_sat:
  {Int.I32.saturating_add(Int.I32.MAX(), i32(1)) == Int.I32.MAX() : Int.I32}

law i32_add_sat_low:
  {Int.I32.saturating_add(Int.I32.MIN(), n32(1)) == Int.I32.MIN() : Int.I32}

law i64_add_checked:
  {Int.I64.checked_add(Int.I64.MAX(), i64(1)) == None{} : Maybe<&2, Int.I64>}

law i64_add_sat:
  {Int.I64.saturating_add(Int.I64.MAX(), i64(1)) == Int.I64.MAX() : Int.I64}

# MIN - 1 in each mode.
law i32_sub_checked:
  {Int.I32.checked_sub(Int.I32.MIN(), i32(1)) == None{} : Maybe<&2, Int.I32>}

law i32_sub_sat_high:
  {Int.I32.saturating_sub(Int.I32.MAX(), n32(1)) == Int.I32.MAX() : Int.I32}

law i64_sub_sat:
  {Int.I64.saturating_sub(Int.I64.MIN(), i64(1)) == Int.I64.MIN() : Int.I64}

law i64_sub_checked:
  {Int.I64.checked_sub(Int.I64.MIN(), i64(1)) == None{} : Maybe<&2, Int.I64>}

# Products past MAX, and past MIN for signed.
law i32_mul_sat_high:
  {Int.I32.saturating_mul(Int.I32.MAX(), i32(2)) == Int.I32.MAX() : Int.I32}

law i32_mul_sat_low:
  {Int.I32.saturating_mul(Int.I32.MAX(), n32(2)) == Int.I32.MIN() : Int.I32}

law i32_mul_checked_neg:
  {Int.I32.checked_mul(n32(3), n32(4)) == Some{i32(12)} : Maybe<&2, Int.I32>}

law i64_mul_checked_min_neg1:
  {Int.I64.checked_mul(Int.I64.MIN(), n64(1)) == None{} : Maybe<&2, Int.I64>}

law i64_mul_sat_min_neg1:
  {Int.I64.saturating_mul(Int.I64.MIN(), n64(1)) == Int.I64.MAX() : Int.I64}

# Sign edges: MIN / -1 is the one quotient that overflows.
law i32_div_min_neg1:
  {Int.I32.div(Int.I32.MIN(), n32(1)) == Int.I32.MIN() : Int.I32}

law i32_mod_min_neg1:
  {Int.I32.mod(Int.I32.MIN(), n32(1)) == i32(0) : Int.I32}

law i32_checked_div_min_neg1:
  {Int.I32.checked_div(Int.I32.MIN(), n32(1)) == None{} : Maybe<&2, Int.I32>}

law i64_checked_mod_min_neg1:
  {Int.I64.checked_mod(Int.I64.MIN(), n64(1)) == None{} : Maybe<&2, Int.I64>}

law i64_checked_div_min_1:
  {Int.I64.checked_div(Int.I64.MIN(), i64(1)) == Some{Int.I64.MIN()} :
    Maybe<&2, Int.I64>}

law i32_neg_min:
  {Int.I32.neg(Int.I32.MIN()) == Int.I32.MIN() : Int.I32}

law i64_abs_min:
  {Int.I64.abs(Int.I64.MIN()) == Int.I64.MIN() : Int.I64}

law i64_abs_neg:
  {Int.I64.abs(n64(5)) == i64(5) : Int.I64}

# Division truncates toward zero; the remainder takes the sign of the dividend.
law i32_div_nk:
  {Int.I32.div(n32(7), i32(2)) == n32(3) : Int.I32}

law i32_mod_nk:
  {Int.I32.mod(n32(7), i32(2)) == n32(1) : Int.I32}

law i32_div_kn:
  {Int.I32.div(i32(7), n32(2)) == n32(3) : Int.I32}

law i32_mod_kn:
  {Int.I32.mod(i32(7), n32(2)) == i32(1) : Int.I32}

law i64_div_nn:
  {Int.I64.div(n64(7), n64(2)) == i64(3) : Int.I64}

law i64_mod_nn:
  {Int.I64.mod(n64(7), n64(2)) == n64(1) : Int.I64}

law i32_mod_zero:
  {Int.I32.mod(n32(9), i32(0)) == n32(9) : Int.I32}

# Bit operations and shifts.
law u16_and:
  {Int.U16.and(u16(65280), u16(4080)) == u16(3840) : Int.U16}

law u16_or:
  {Int.U16.or(u16(65280), u16(4080)) == u16(65520) : Int.U16}

law u8_xor:
  {Int.U8.xor(u8(255), u8(15)) == u8(240) : Int.U8}

law u64_not:
  {Int.U64.not(Int.U64.MIN()) == Int.U64.MAX() : Int.U64}

law i32_not:
  {Int.I32.not(i32(0)) == n32(1) : Int.I32}

law u8_shl:
  {Int.U8.shl(u8(1), 7n) == u8(128) : Int.U8}

law u8_shl_out:
  {Int.U8.shl(u8(1), 8n) == u8(0) : Int.U8}

law u64_shr:
  {Int.U64.shr(Int.U64.MAX(), 63n) == u64(1) : Int.U64}

law i64_shr_sign:
  {Int.I64.shr(Int.I64.MIN(), 63n) == n64(1) : Int.I64}

law i32_shr_neg:
  {Int.I32.shr(n32(8), 1n) == n32(4) : Int.I32}

law i32_shr_pos:
  {Int.I32.shr(Int.I32.MAX(), 30n) == i32(1) : Int.I32}

# Decimal text.
law u8_read_max:
  {Int.U8.read("255") == Some{Int.U8.MAX()} : Maybe<&2, Int.U8>}

law u8_read_over:
  {Int.U8.read("256") == None{} : Maybe<&2, Int.U8>}

law u16_read_bad:
  {Int.U16.read("12a") == None{} : Maybe<&2, Int.U16>}

law u16_read_empty:
  {Int.U16.read("") == None{} : Maybe<&2, Int.U16>}

law u64_read_max:
  {Int.U64.read("18446744073709551615") == Some{Int.U64.MAX()} :
    Maybe<&2, Int.U64>}

law u64_read_over:
  {Int.U64.read("18446744073709551616") == None{} : Maybe<&2, Int.U64>}

law u64_read_neg:
  {Int.U64.read("-1") == None{} : Maybe<&2, Int.U64>}

law i32_read_min:
  {Int.I32.read("-2147483648") == Some{Int.I32.MIN()} : Maybe<&2, Int.I32>}

law i32_read_under:
  {Int.I32.read("-2147483649") == None{} : Maybe<&2, Int.I32>}

law i32_read_over:
  {Int.I32.read("2147483648") == None{} : Maybe<&2, Int.I32>}

law i32_read_dash:
  {Int.I32.read("-") == None{} : Maybe<&2, Int.I32>}

law i64_read_max:
  {Int.I64.read("9223372036854775807") == Some{Int.I64.MAX()} :
    Maybe<&2, Int.I64>}

law i64_read_neg:
  {Int.I64.read("-42") == Some{n64(42)} : Maybe<&2, Int.I64>}

law i64_read_roundtrip:
  {Int.I64.read(Int.I64.show(Int.I64.MIN())) == Some{Int.I64.MIN()} :
    Maybe<&2, Int.I64>}

# Radix text: lowercase digits out, either case in, and an optional sign.
law u8_show_bin:
  {Int.U8.show_radix(2, Int.U8.MAX()) == "11111111" : String}

law u16_show_b36:
  {Int.U16.show_radix(36, Int.U16.MAX()) == "1ekf" : String}

law u32_show_hex:
  {Int.U32.show_radix(16, 4294967295) == "ffffffff" : String}

law i32_show_hex_min:
  {Int.I32.show_radix(16, Int.I32.MIN()) == "-80000000" : String}

law u64_show_b36:
  {Int.U64.show_radix(36, Int.U64.MAX()) == "3w5e11264sgsf" : String}

law i64_show_oct_min:
  {Int.I64.show_radix(8, Int.I64.MIN()) == "-1000000000000000000000" : String}

law u8_read_hex_upper:
  {Int.U8.read_radix(16, "FF") == Some{Int.U8.MAX()} : Maybe<&2, Int.U8>}

law u8_read_plus:
  {Int.U8.read_radix(10, "+7") == Some{u8(7)} : Maybe<&2, Int.U8>}

law u8_read_minus:
  {Int.U8.read_radix(10, "-0") == None{} : Maybe<&2, Int.U8>}

law u8_read_bad_radix:
  {Int.U8.read_radix(37, "1") == None{} : Maybe<&2, Int.U8>}

law u8_read_digit_over_radix:
  {Int.U8.read_radix(2, "102") == None{} : Maybe<&2, Int.U8>}

law u32_read_hex_over:
  {Int.U32.read_radix(16, "100000000") == None{} : Maybe<&2, U32>}

law i32_read_hex_min:
  {Int.I32.read_radix(16, "-80000000") == Some{Int.I32.MIN()} :
    Maybe<&2, Int.I32>}

law i32_read_hex_under:
  {Int.I32.read_radix(16, "-80000001") == None{} : Maybe<&2, Int.I32>}

law i32_read_hex_over:
  {Int.I32.read_radix(16, "80000000") == None{} : Maybe<&2, Int.I32>}

law u64_read_b36_over:
  {Int.U64.read_radix(36, "3w5e11264sgsg") == None{} : Maybe<&2, Int.U64>}

law i64_read_bin_sign:
  {Int.I64.read_radix(2, "-101") == Some{n64(5)} : Maybe<&2, Int.I64>}

# True when ok holds for each of the f radices from r up.
def radices(~ok: U32 -> Bool, f: Nat, +r: U32) -> Bool:
  match f:
    case 0n:
      True{}
    case 1n+g:
      Bool.and(ok(r), radices(~ok, g, U32.add(r, 1)))

def same.i32(x: Int.I32, m: Maybe<&2, Int.I32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{y}:
      Int.I32.is_eq(x, y)

def rt.i32(+r: U32, +x: Int.I32) -> Bool:
  same.i32(x, Int.I32.read_radix(r, Int.I32.show_radix(r, x)))

def rt.i32.ends(r0: U32) -> Bool:
  +r = {r0 : U32}
  Bool.and(Bool.and(rt.i32(r, Int.I32.MIN()), rt.i32(r, Int.I32.MAX())),
    Bool.and(rt.i32(r, n32(1)), rt.i32(r, i32(0))))

def same.u64(x: Int.U64, m: Maybe<&2, Int.U64>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{y}:
      Int.U64.is_eq(x, y)

def rt.u64(+r: U32, +x: Int.U64) -> Bool:
  same.u64(x, Int.U64.read_radix(r, Int.U64.show_radix(r, x)))

def rt.u64.ends(r0: U32) -> Bool:
  +r = {r0 : U32}
  Bool.and(rt.u64(r, Int.U64.MIN()), rt.u64(r, Int.U64.MAX()))

def same.i64(x: Int.I64, m: Maybe<&2, Int.I64>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{y}:
      Int.I64.is_eq(x, y)

def rt.i64(+r: U32, +x: Int.I64) -> Bool:
  same.i64(x, Int.I64.read_radix(r, Int.I64.show_radix(r, x)))

def rt.i64.ends(r0: U32) -> Bool:
  +r = {r0 : U32}
  Bool.and(Bool.and(rt.i64(r, Int.I64.MIN()), rt.i64(r, Int.I64.MAX())),
    Bool.and(rt.i64(r, n64(1)), rt.i64(r, i64(0))))

# Boundary fixtures for the widths without a universal radix proof.
law i32_radix_roundtrip:
  {radices(~rt.i32.ends, 35n, 2) == True{} : Bool}

law u64_radix_roundtrip:
  {radices(~rt.u64.ends, 35n, 2) == True{} : Bool}

law i64_radix_roundtrip:
  {radices(~rt.i64.ends, 35n, 2) == True{} : Bool}

# Conversions: narrowing truncates, signed widening sign-extends.
law u8_from_u32_wraps:
  {Int.U8.from_u32(256) == u8(0) : Int.U8}

law u64_to_u32_truncates:
  {Int.U64.to_u32(Int.U64.MAX()) == 4294967295 : U32}

law i32_to_u32_neg:
  {Int.I32.to_u32(n32(1)) == 4294967295 : U32}

law i64_to_u32_neg:
  {Int.I64.to_u32(n64(1)) == 4294967295 : U32}

law u8_from_nat_wraps:
  {Int.U8.from_nat(257n) == u8(1) : Int.U8}

law u16_to_nat:
  {Int.U16.to_nat(Int.U16.from_u32(1000)) == 1000n : Nat}

law i32_to_nat_neg:
  {Int.I32.to_nat(n32(1)) == None{} : Maybe<&2, Nat>}

law i64_to_nat_neg:
  {Int.I64.to_nat(Int.I64.MIN()) == None{} : Maybe<&2, Nat>}

law i64_from_nat:
  {Int.I64.from_nat(7n) == i64(7) : Int.I64}
