import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ../lemmas/lemmas.bend as Lemmas
import ./sub-proof.bend as SubProof
import ./mul-proof.bend as MulProof
import ./narrow-proof.bend as NarrowProof
import ./radix-proof.bend as RadixProof

# Compare the wrapper conversions before introducing the concrete modulus.
def wrapped(~op: Nat -> Nat -> Nat,
  +x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat,
  ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {c == Nat.mod(op(a, b), m) : Nat}) -> {z == Nat.mod(op(x, y), m) : Nat}:
  %Equal.sym(Nat, x, a, ex) : {z == Nat.mod(op(_, y), m) : Nat}
  %Equal.sym(Nat, y, b, ey) : {z == Nat.mod(op(a, _), m) : Nat}
  %Equal.sym(Nat, z, c, ez) : {_ == Nat.mod(op(a, b), m) : Nat}
  h

def Laws.u64_add_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      wrapped(~Nat.add, Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y}),
        Int.U64.to_nat(Int.U64.add(Int.U64{x}, Int.U64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.add(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, Lemmas.word_add_mod(64n, x, y))

def Laws.u64_mul_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      wrapped(~(a => b => Nat.mul(a, b)), Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y}),
        Int.U64.to_nat(Int.U64.mul(Int.U64{x}, Int.U64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.mul(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, Lemmas.word_mul_mod(64n, x, y))

def Laws.i32_add_residue(a, b):
  match a b:
    case Int.I32{+x} Int.I32{+y}:
      wrapped(~Nat.add, Laws.i32_residue(Int.I32{x}), Laws.i32_residue(Int.I32{y}),
        Laws.i32_residue(Int.I32.add(Int.I32{x}, Int.I32{y})),
        U32.to_nat(x), U32.to_nat(y), U32.to_nat(U32.add(x, y)),
        Lemmas.pow2(32n), {==}, {==}, {==}, Lemmas.u32_add_mod(x, y))

def Laws.i32_mul_residue(a, b):
  match a b:
    case Int.I32{+x} Int.I32{+y}:
      wrapped(~(a => b => Nat.mul(a, b)), Laws.i32_residue(Int.I32{x}), Laws.i32_residue(Int.I32{y}),
        Laws.i32_residue(Int.I32.mul(Int.I32{x}, Int.I32{y})),
        U32.to_nat(x), U32.to_nat(y), U32.to_nat(U32.mul(x, y)),
        Lemmas.pow2(32n), {==}, {==}, {==}, Lemmas.u32_mul_mod(x, y))

def Laws.i64_add_residue(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      wrapped(~Nat.add, Laws.i64_residue(Int.I64{x}), Laws.i64_residue(Int.I64{y}),
        Laws.i64_residue(Int.I64.add(Int.I64{x}, Int.I64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.add(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, Lemmas.word_add_mod(64n, x, y))

def Laws.i64_mul_residue(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      wrapped(~(a => b => Nat.mul(a, b)), Laws.i64_residue(Int.I64{x}), Laws.i64_residue(Int.I64{y}),
        Laws.i64_residue(Int.I64.mul(Int.I64{x}, Int.I64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.mul(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, Lemmas.word_mul_mod(64n, x, y))

def xor_false(h: Bool) -> {Bool.xor(h, False{}) == h : Bool}:
  match h:
    case False{}:
      {==}
    case True{}:
      {==}

def xor_sign.low(+p: Nat, +h: Bool, +t: Word(1n+p)) ->
  {Word.to_nat(1n+(1n+p), WCon{Bool.xor(h, False{}), t}) ==
    Lemmas.bit(h, Word.to_nat(1n+p, t)) : Nat}:
  %Equal.sym(Bool, Bool.xor(h, False{}), h, xor_false(h)) :
    {Word.to_nat(1n+(1n+p), WCon{_, t}) == Lemmas.bit(h, Word.to_nat(1n+p, t)) : Nat}
  Equal.sym(Nat, Lemmas.bit(h, Word.to_nat(1n+p, t)),
    Word.to_nat(2n+p, WCon{h, t}), Lemmas.to_nat_con(1n+p, h, t))

def xor_sign(+n: Nat, +w: Word(1n+n)) ->
  {Word.to_nat(1n+n, Word.xor(1n+n, w, Int.Int.min(1n+n, True{}))) == Laws.signed_rank(n, w) : Nat}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      {==}
    case 1n+ +p WCon{+h, +t}:
      Equal.trans(Nat,
        Word.to_nat(1n+(1n+p), WCon{Bool.xor(h, False{}), Word.xor(1n+p, t, Int.Int.min(1n+p, True{}))}),
        Lemmas.bit(h, Word.to_nat(1n+p, Word.xor(1n+p, t, Int.Int.min(1n+p, True{})))),
        Lemmas.bit(h, Laws.signed_rank(p, t)),
        xor_sign.low(p, h, Word.xor(1n+p, t, Int.Int.min(1n+p, True{}))),
        Equal.cong(Nat, Nat, r => Lemmas.bit(h, r),
          Word.to_nat(1n+p, Word.xor(1n+p, t, Int.Int.min(1n+p, True{}))),
          Laws.signed_rank(p, t), xor_sign(p, t)))

def word_cmp_signed(+n: Nat, +x: Word(1n+n), +y: Word(1n+n)) ->
  {Int.Int.cmp(1n+n, True{}, x, y) == Nat.cmp(Laws.signed_rank(n, x), Laws.signed_rank(n, y)) : Cmp}:
  %xor_sign(n, x) : {Int.Int.cmp(1n+n, True{}, x, y) == Nat.cmp(_, Laws.signed_rank(n, y)) : Cmp}
  %xor_sign(n, y) : {Int.Int.cmp(1n+n, True{}, x, y) ==
    Nat.cmp(Word.to_nat(1n+n, Word.xor(1n+n, x, Int.Int.min(1n+n, True{}))), _) : Cmp}
  Lemmas.word_cmp_nat(1n+n, Word.xor(1n+n, x, Int.Int.min(1n+n, True{})),
    Word.xor(1n+n, y, Int.Int.min(1n+n, True{})))

def Laws.i64_cmp_int(a, b):
  match a b:
    case Int.I64{x} Int.I64{y}:
      word_cmp_signed(63n, x, y)

def Laws.i32_cmp_int(a, b):
  match a b:
    case Int.I32{U32{x}} Int.I32{U32{y}}:
      word_cmp_signed(31n, x, y)

def Laws.u8_cmp_nat(a, b):
  match a b:
    case Int.U8{x} Int.U8{y}:
      Lemmas.u32_cmp_nat(x, y)

def Laws.u16_cmp_nat(a, b):
  match a b:
    case Int.U16{x} Int.U16{y}:
      Lemmas.u32_cmp_nat(x, y)

def Laws.u64_cmp_nat(a, b):
  match a b:
    case Int.U64{x} Int.U64{y}:
      Lemmas.word_cmp_nat(64n, x, y)

def Laws.u8_add_wrap():
  {==}

def Laws.u8_add_checked():
  {==}

def Laws.u8_add_checked_fits():
  {==}

def Laws.u8_add_sat():
  {==}

def Laws.u16_add_wrap():
  {==}

def Laws.u16_add_checked():
  {==}

def Laws.u16_add_sat():
  {==}

def Laws.i32_add_checked():
  {==}

def Laws.i32_add_checked_neg():
  {==}

def Laws.i32_add_sat():
  {==}

def Laws.i32_add_sat_low():
  {==}

def Laws.i64_add_checked():
  {==}

def Laws.i64_add_sat():
  {==}

def Laws.u8_sub_wrap():
  {==}

def Laws.i32_sub_checked():
  {==}

def Laws.i32_sub_sat_high():
  {==}

def Laws.i64_sub_sat():
  {==}

def Laws.i64_sub_checked():
  {==}

def Laws.u8_mul_wrap():
  {==}

def Laws.u8_mul_checked():
  {==}

def Laws.u8_mul_checked_fits():
  {==}

def Laws.u16_mul_sat():
  {==}

def Laws.i32_mul_sat_high():
  {==}

def Laws.i32_mul_sat_low():
  {==}

def Laws.i32_mul_checked_neg():
  {==}

def Laws.i64_mul_checked_min_neg1():
  {==}

def Laws.i64_mul_sat_min_neg1():
  {==}

def Laws.i32_div_min_neg1():
  {==}

def Laws.i32_mod_min_neg1():
  {==}

def Laws.i32_checked_div_min_neg1():
  {==}

def Laws.i64_checked_mod_min_neg1():
  {==}

def Laws.i64_checked_div_min_1():
  {==}

def Laws.i32_neg_min():
  {==}

def Laws.i64_abs_min():
  {==}

def Laws.i64_abs_neg():
  {==}

def Laws.i32_div_nk():
  {==}

def Laws.i32_mod_nk():
  {==}

def Laws.i32_div_kn():
  {==}

def Laws.i32_mod_kn():
  {==}

def Laws.i64_div_nn():
  {==}

def Laws.i64_mod_nn():
  {==}

def Laws.i32_mod_zero():
  {==}

def Laws.u16_and():
  {==}

def Laws.u16_or():
  {==}

def Laws.u8_xor():
  {==}

def Laws.u64_not():
  {==}

def Laws.i32_not():
  {==}

def Laws.u8_shl():
  {==}

def Laws.u8_shl_out():
  {==}

def Laws.u64_shr():
  {==}

def Laws.i64_shr_sign():
  {==}

def Laws.i32_shr_neg():
  {==}

def Laws.i32_shr_pos():
  {==}

def Laws.u8_read_max():
  {==}

def Laws.u8_read_over():
  {==}

def Laws.u16_read_bad():
  {==}

def Laws.u16_read_empty():
  {==}

def Laws.u64_read_max():
  {==}

def Laws.u64_read_over():
  {==}

def Laws.u64_read_neg():
  {==}

def Laws.i32_read_min():
  {==}

def Laws.i32_read_under():
  {==}

def Laws.i32_read_over():
  {==}

def Laws.i32_read_dash():
  {==}

def Laws.i64_read_max():
  {==}

def Laws.i64_read_neg():
  {==}

def Laws.i64_read_roundtrip():
  {==}

def Laws.u8_show_bin():
  {==}

def Laws.u16_show_b36():
  {==}

def Laws.u32_show_hex():
  {==}

def Laws.i32_show_hex_min():
  {==}

def Laws.u64_show_b36():
  {==}

def Laws.i64_show_oct_min():
  {==}

def Laws.u8_read_hex_upper():
  {==}

def Laws.u8_read_plus():
  {==}

def Laws.u8_read_minus():
  {==}

def Laws.u8_read_bad_radix():
  {==}

def Laws.u8_read_digit_over_radix():
  {==}

def Laws.u32_read_hex_over():
  {==}

def Laws.i32_read_hex_min():
  {==}

def Laws.i32_read_hex_under():
  {==}

def Laws.i32_read_hex_over():
  {==}

def Laws.u64_read_b36_over():
  {==}

def Laws.i64_read_bin_sign():
  {==}

def Laws.i32_radix_roundtrip():
  {==}

def Laws.u64_radix_roundtrip():
  {==}

def Laws.i64_radix_roundtrip():
  {==}

def Laws.u8_from_u32_wraps():
  {==}

def Laws.u64_to_u32_truncates():
  {==}

def Laws.i32_to_u32_neg():
  {==}

def Laws.i64_to_u32_neg():
  {==}

def Laws.u8_from_nat_wraps():
  {==}

def Laws.u16_to_nat():
  {==}

def Laws.i32_to_nat_neg():
  {==}

def Laws.i64_to_nat_neg():
  {==}

def Laws.i64_from_nat():
  {==}
