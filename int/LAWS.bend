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
      Int.W64.to_nat(w)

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

law i32_radix_inverse:
  for +r: U32
  for +a: Int.I32
  for lo: MNat.le(2n, U32.to_nat(r))
  for hi: MNat.le(U32.to_nat(r), 36n)
  {Int.I32.read_radix(r, Int.I32.show_radix(r, a)) == Some{a} : Maybe<&2, Int.I32>}

law u64_radix_inverse:
  for +r: U32
  for +a: Int.U64
  for lo: MNat.le(2n, U32.to_nat(r))
  for hi: MNat.le(U32.to_nat(r), 36n)
  {Int.U64.read_radix(r, Int.U64.show_radix(r, a)) == Some{a} : Maybe<&2, Int.U64>}

law i64_radix_inverse:
  for +r: U32
  for +a: Int.I64
  for lo: MNat.le(2n, U32.to_nat(r))
  for hi: MNat.le(U32.to_nat(r), 36n)
  {Int.I64.read_radix(r, Int.I64.show_radix(r, a)) == Some{a} : Maybe<&2, Int.I64>}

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

# The sign bit is in the high half, so the rank is rank(hi) * 2^32 + lo.
def i64_rank(a: Int.I64) -> Nat:
  match a:
    case Int.I64{Int.W64{hi, lo}}:
      Nat.add(U32.to_nat(lo), Int.W64.scale(32n, i32_rank(Int.I32{hi})))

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

# Bit i of a value, counted from the lowest.
def bit_at(i: Nat, v: Nat) -> Bool:
  match i:
    case 0n:
      Nat.is_eq(Nat.mod(v, 2n), 1n)
    case 1n+j:
      bit_at(j, Nat.div(v, 2n))

# Every bit of a & b, a | b and a ^ b comes from the same bit of a and of b.
def bitwise(+i: Nat, +a: Nat, +b: Nat, both: Nat, either: Nat, differ: Nat) -> Type:
  {bit_at(i, both) == Bool.and(bit_at(i, a), bit_at(i, b)) : Bool} &
  {bit_at(i, either) == Bool.or(bit_at(i, a), bit_at(i, b)) : Bool} &
  {bit_at(i, differ) == Bool.xor(bit_at(i, a), bit_at(i, b)) : Bool}

law u8_bits:
  for +a: Int.U8
  for +b: Int.U8
  for +i: Nat
  bitwise(i, Int.U8.to_nat(a), Int.U8.to_nat(b),
    Int.U8.to_nat(Int.U8.and(a, b)), Int.U8.to_nat(Int.U8.or(a, b)), Int.U8.to_nat(Int.U8.xor(a, b)))

law u16_bits:
  for +a: Int.U16
  for +b: Int.U16
  for +i: Nat
  bitwise(i, Int.U16.to_nat(a), Int.U16.to_nat(b),
    Int.U16.to_nat(Int.U16.and(a, b)), Int.U16.to_nat(Int.U16.or(a, b)), Int.U16.to_nat(Int.U16.xor(a, b)))

law u64_bits:
  for +a: Int.U64
  for +b: Int.U64
  for +i: Nat
  bitwise(i, Int.U64.to_nat(a), Int.U64.to_nat(b),
    Int.U64.to_nat(Int.U64.and(a, b)), Int.U64.to_nat(Int.U64.or(a, b)), Int.U64.to_nat(Int.U64.xor(a, b)))

law i32_bits:
  for +a: Int.I32
  for +b: Int.I32
  for +i: Nat
  bitwise(i, i32_residue(a), i32_residue(b),
    i32_residue(Int.I32.and(a, b)), i32_residue(Int.I32.or(a, b)), i32_residue(Int.I32.xor(a, b)))

law i64_bits:
  for +a: Int.I64
  for +b: Int.I64
  for +i: Nat
  bitwise(i, i64_residue(a), i64_residue(b),
    i64_residue(Int.I64.and(a, b)), i64_residue(Int.I64.or(a, b)), i64_residue(Int.I64.xor(a, b)))

# a and not a add up to the largest value, 2^width - 1.
law u8_not_nat:
  for +a: Int.U8
  for va: u8_valid(a)
  {1n+Nat.add(Int.U8.to_nat(Int.U8.not(a)), Int.U8.to_nat(a)) == Lemmas.pow2(8n) : Nat}

law u16_not_nat:
  for +a: Int.U16
  for va: u16_valid(a)
  {1n+Nat.add(Int.U16.to_nat(Int.U16.not(a)), Int.U16.to_nat(a)) == Lemmas.pow2(16n) : Nat}

law u64_not_nat:
  for +a: Int.U64
  {1n+Nat.add(Int.U64.to_nat(Int.U64.not(a)), Int.U64.to_nat(a)) == Lemmas.pow2(64n) : Nat}

law i32_not_nat:
  for +a: Int.I32
  {1n+Nat.add(i32_residue(Int.I32.not(a)), i32_residue(a)) == Lemmas.pow2(32n) : Nat}

law i64_not_nat:
  for +a: Int.I64
  {1n+Nat.add(i64_residue(Int.I64.not(a)), i64_residue(a)) == Lemmas.pow2(64n) : Nat}

# A left shift multiplies by 2^k and keeps the residue, for every k.
law u8_shl_nat:
  for +a: Int.U8
  for +k: Nat
  {Int.U8.to_nat(Int.U8.shl(a, k)) == Nat.mod(Nat.mul(Int.U8.to_nat(a), Lemmas.pow2(k)), Lemmas.pow2(8n)) : Nat}

law u16_shl_nat:
  for +a: Int.U16
  for +k: Nat
  {Int.U16.to_nat(Int.U16.shl(a, k)) == Nat.mod(Nat.mul(Int.U16.to_nat(a), Lemmas.pow2(k)), Lemmas.pow2(16n)) : Nat}

law u64_shl_nat:
  for +a: Int.U64
  for +k: Nat
  {Int.U64.to_nat(Int.U64.shl(a, k)) == Nat.mod(Nat.mul(Int.U64.to_nat(a), Lemmas.pow2(k)), Lemmas.pow2(64n)) : Nat}

law i32_shl_nat:
  for +a: Int.I32
  for +k: Nat
  {i32_residue(Int.I32.shl(a, k)) == Nat.mod(Nat.mul(i32_residue(a), Lemmas.pow2(k)), Lemmas.pow2(32n)) : Nat}

law i64_shl_nat:
  for +a: Int.I64
  for +k: Nat
  {i64_residue(Int.I64.shl(a, k)) == Nat.mod(Nat.mul(i64_residue(a), Lemmas.pow2(k)), Lemmas.pow2(64n)) : Nat}

# An unsigned right shift divides by 2^k, for every k.
law u8_shr_nat:
  for +a: Int.U8
  for +k: Nat
  {Int.U8.to_nat(Int.U8.shr(a, k)) == Nat.div(Int.U8.to_nat(a), Lemmas.pow2(k)) : Nat}

law u16_shr_nat:
  for +a: Int.U16
  for +k: Nat
  {Int.U16.to_nat(Int.U16.shr(a, k)) == Nat.div(Int.U16.to_nat(a), Lemmas.pow2(k)) : Nat}

law u64_shr_nat:
  for +a: Int.U64
  for +k: Nat
  {Int.U64.to_nat(Int.U64.shr(a, k)) == Nat.div(Int.U64.to_nat(a), Lemmas.pow2(k)) : Nat}

# A signed right shift divides by 2^k and rounds down. A rank r stands for r - h,
# and floor((r - h) / d) + h is (r + h * (d - 1)) / d.
def floor_rank(+r: Nat, +h: Nat, +d: Nat) -> Nat:
  Nat.div(Nat.add(r, Nat.mul(h, Nat.sub(d, 1n))), d)

law i32_shr_int:
  for +a: Int.I32
  for +k: Nat
  {i32_rank(Int.I32.shr(a, k)) == floor_rank(i32_rank(a), Lemmas.pow2(31n), Lemmas.pow2(k)) : Nat}

law i64_shr_int:
  for +a: Int.I64
  for +k: Nat
  {i64_rank(Int.I64.shr(a, k)) == floor_rank(i64_rank(a), Lemmas.pow2(63n), Lemmas.pow2(k)) : Nat}

# -a has rank 2h - r and |a| has rank h + |r - h|. Both wrap only for MIN.
law i32_neg_int:
  for +a: Int.I32
  {i32_rank(Int.I32.neg(a)) ==
    Nat.mod(Nat.sub(Lemmas.pow2(32n), i32_rank(a)), Lemmas.pow2(32n)) : Nat}

law i32_abs_int:
  for +a: Int.I32
  {i32_rank(Int.I32.abs(a)) ==
    Nat.mod(Nat.add(Lemmas.pow2(31n), mag(i32_rank(a), Lemmas.pow2(31n))), Lemmas.pow2(32n)) : Nat}

law i64_neg_int:
  for +a: Int.I64
  {i64_rank(Int.I64.neg(a)) ==
    Nat.mod(Nat.sub(Lemmas.pow2(64n), i64_rank(a)), Lemmas.pow2(64n)) : Nat}

law i64_abs_int:
  for +a: Int.I64
  {i64_rank(Int.I64.abs(a)) ==
    Nat.mod(Nat.add(Lemmas.pow2(63n), mag(i64_rank(a), Lemmas.pow2(63n))), Lemmas.pow2(64n)) : Nat}

# Narrowing keeps the residue. Widening an unsigned value keeps the value.
law u8_from_u32_nat:
  for +x: U32
  {Int.U8.to_nat(Int.U8.from_u32(x)) == Nat.mod(U32.to_nat(x), Lemmas.pow2(8n)) : Nat}

law u8_from_nat_mod:
  for +n: Nat
  {Int.U8.to_nat(Int.U8.from_nat(n)) == Nat.mod(n, Lemmas.pow2(8n)) : Nat}

law u16_from_u32_nat:
  for +x: U32
  {Int.U16.to_nat(Int.U16.from_u32(x)) == Nat.mod(U32.to_nat(x), Lemmas.pow2(16n)) : Nat}

law u16_from_nat_mod:
  for +n: Nat
  {Int.U16.to_nat(Int.U16.from_nat(n)) == Nat.mod(n, Lemmas.pow2(16n)) : Nat}

law u64_from_u32_nat:
  for +x: U32
  {Int.U64.to_nat(Int.U64.from_u32(x)) == U32.to_nat(x) : Nat}

law u64_from_nat_mod:
  for +n: Nat
  {Int.U64.to_nat(Int.U64.from_nat(n)) == Nat.mod(n, Lemmas.pow2(64n)) : Nat}

law u64_to_u32_mod:
  for +a: Int.U64
  {U32.to_nat(Int.U64.to_u32(a)) == Nat.mod(Int.U64.to_nat(a), Lemmas.pow2(32n)) : Nat}

law i32_from_u32_nat:
  for +x: U32
  {i32_residue(Int.I32.from_u32(x)) == U32.to_nat(x) : Nat}

law i32_from_nat_mod:
  for +n: Nat
  {i32_residue(Int.I32.from_nat(n)) == Nat.mod(n, Lemmas.pow2(32n)) : Nat}

law i64_from_u32_nat:
  for +x: U32
  {i64_residue(Int.I64.from_u32(x)) == U32.to_nat(x) : Nat}

law i64_from_nat_mod:
  for +n: Nat
  {i64_residue(Int.I64.from_nat(n)) == Nat.mod(n, Lemmas.pow2(64n)) : Nat}

law i64_to_u32_mod:
  for +a: Int.I64
  {U32.to_nat(Int.I64.to_u32(a)) == Nat.mod(i64_residue(a), Lemmas.pow2(32n)) : Nat}

# A signed value converts to Nat exactly when it is not negative.
law i32_to_nat_int:
  for +a: Int.I32
  {Int.I32.to_nat(a) ==
    checked_result(Nat.is_lt(i32_rank(a), Lemmas.pow2(31n)), Nat.sub(i32_rank(a), Lemmas.pow2(31n))) : Maybe<&2, Nat>}

law i64_to_nat_int:
  for +a: Int.I64
  {Int.I64.to_nat(a) ==
    checked_result(Nat.is_lt(i64_rank(a), Lemmas.pow2(63n)), Nat.sub(i64_rank(a), Lemmas.pow2(63n))) : Maybe<&2, Nat>}

# Sign extension keeps the value: both sides are a + 2^31 + 2^63.
law i64_from_i32_int:
  for +a: Int.I32
  {Nat.add(i64_rank(Int.I64.from_i32(a)), Lemmas.pow2(31n)) ==
    Nat.add(i32_rank(a), Lemmas.pow2(63n)) : Nat}
