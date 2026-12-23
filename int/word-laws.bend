# The 64-bit laws of LAWS.bend, stated over the bit-list model.
import Base
import ./word-model.bend as M
import ./LAWS.bend as Laws
import ../lemmas/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

law u64_add_nat:
  for +a: M.U64
  for +b: M.U64
  {M.U64.to_nat(M.U64.add(a, b)) ==
    Nat.mod(Nat.add(M.U64.to_nat(a), M.U64.to_nat(b)), Lemmas.pow2(64n)) : Nat}

law u64_mul_nat:
  for +a: M.U64
  for +b: M.U64
  {M.U64.to_nat(M.U64.mul(a, b)) ==
    Nat.mod(Nat.mul(M.U64.to_nat(a), M.U64.to_nat(b)), Lemmas.pow2(64n)) : Nat}

law u64_sub_residue:
  for +a: M.U64
  for +b: M.U64
  {M.U64.to_nat(M.U64.sub(a, b)) ==
    Laws.wrap_sub(M.U64.to_nat(a), M.U64.to_nat(b), Lemmas.pow2(64n)) : Nat}

law u64_divmod_nat:
  for +a: M.U64
  for +b: M.U64
  {M.U64.to_nat(M.U64.div(a, b)) ==
    Nat.div(M.U64.to_nat(a), M.U64.to_nat(b)) : Nat} &
  {M.U64.to_nat(M.U64.mod(a, b)) ==
    Nat.mod(M.U64.to_nat(a), M.U64.to_nat(b)) : Nat}

law u64_add_overflow_nat:
  for +a: M.U64
  for +b: M.U64
  {M.U64.checked_add(a, b) ==
    Laws.checked_value(M.U64, Bool.not(Nat.is_lt(Nat.add(M.U64.to_nat(a), M.U64.to_nat(b)), Lemmas.pow2(64n))),
      M.U64.add(a, b)) : Maybe<&2, M.U64>} &
  {M.U64.saturating_add(a, b) ==
    Bool.pick(M.U64, Bool.not(Nat.is_lt(Nat.add(M.U64.to_nat(a), M.U64.to_nat(b)), Lemmas.pow2(64n))),
      M.U64.MAX(), M.U64.add(a, b)) : M.U64}

law u64_mul_overflow_nat:
  for +a: M.U64
  for +b: M.U64
  {M.U64.checked_mul(a, b) ==
    Laws.checked_value(M.U64, Bool.not(Nat.is_lt(Nat.mul(M.U64.to_nat(a), M.U64.to_nat(b)), Lemmas.pow2(64n))),
      M.U64.mul(a, b)) : Maybe<&2, M.U64>} &
  {M.U64.saturating_mul(a, b) ==
    Bool.pick(M.U64, Bool.not(Nat.is_lt(Nat.mul(M.U64.to_nat(a), M.U64.to_nat(b)), Lemmas.pow2(64n))),
      M.U64.MAX(), M.U64.mul(a, b)) : M.U64}

law u64_checked_divmod_nat:
  for +a: M.U64
  for +b: M.U64
  {M.U64.checked_div(a, b) ==
    Laws.checked_value(M.U64, Nat.is_eq(M.U64.to_nat(b), 0n), M.U64.div(a, b)) : Maybe<&2, M.U64>} &
  {M.U64.checked_mod(a, b) ==
    Laws.checked_value(M.U64, Nat.is_eq(M.U64.to_nat(b), 0n), M.U64.mod(a, b)) : Maybe<&2, M.U64>}

law u64_sub_nat:
  for +a: M.U64
  for +b: M.U64
  {Laws.checked_nat(M.U64, M.U64.to_nat, M.U64.checked_sub(a, b)) ==
    Laws.checked_result(Nat.is_lt(M.U64.to_nat(a), M.U64.to_nat(b)),
      Nat.sub(M.U64.to_nat(a), M.U64.to_nat(b))) : Maybe<&2, Nat>} &
  {M.U64.to_nat(M.U64.saturating_sub(a, b)) ==
    Nat.sub(M.U64.to_nat(a), M.U64.to_nat(b)) : Nat}

def i64_residue(v: M.I64) -> Nat:
  match v:
    case M.I64{w}:
      Word.to_nat(64n, w)

law i64_add_residue:
  for +a: M.I64
  for +b: M.I64
  {i64_residue(M.I64.add(a, b)) ==
    Nat.mod(Nat.add(i64_residue(a), i64_residue(b)), Lemmas.pow2(64n)) : Nat}

law i64_mul_residue:
  for +a: M.I64
  for +b: M.I64
  {i64_residue(M.I64.mul(a, b)) ==
    Nat.mod(Nat.mul(i64_residue(a), i64_residue(b)), Lemmas.pow2(64n)) : Nat}

law i64_sub_residue:
  for +a: M.I64
  for +b: M.I64
  {i64_residue(M.I64.sub(a, b)) ==
    Laws.wrap_sub(i64_residue(a), i64_residue(b), Lemmas.pow2(64n)) : Nat}

law u64_radix_inverse:
  for +r: U32
  for +a: M.U64
  for lo: MNat.le(2n, U32.to_nat(r))
  for hi: MNat.le(U32.to_nat(r), 36n)
  {M.U64.read_radix(r, M.U64.show_radix(r, a)) == Some{a} : Maybe<&2, M.U64>}

law i64_radix_inverse:
  for +r: U32
  for +a: M.I64
  for lo: MNat.le(2n, U32.to_nat(r))
  for hi: MNat.le(U32.to_nat(r), 36n)
  {M.I64.read_radix(r, M.I64.show_radix(r, a)) == Some{a} : Maybe<&2, M.I64>}

law u64_cmp_nat:
  for +a: M.U64
  for +b: M.U64
  {M.U64.cmp(a, b) == Nat.cmp(M.U64.to_nat(a), M.U64.to_nat(b)) : Cmp}

def i64_rank(a: M.I64) -> Nat:
  match a:
    case M.I64{w}:
      Laws.signed_rank(63n, w)

law i64_cmp_int:
  for +a: M.I64
  for +b: M.I64
  {M.I64.cmp(a, b) == Nat.cmp(i64_rank(a), i64_rank(b)) : Cmp}

law i64_add_overflow_int:
  for +a: M.I64
  for +b: M.I64
  {M.I64.checked_add(a, b) ==
    Laws.checked_value(M.I64, Laws.signed_out(Nat.add(i64_rank(a), i64_rank(b)), Lemmas.pow2(63n), Lemmas.pow2(63n)),
      M.I64.add(a, b)) : Maybe<&2, M.I64>} &
  {M.I64.saturating_add(a, b) ==
    Laws.saturated(M.I64, Laws.signed_out(Nat.add(i64_rank(a), i64_rank(b)), Lemmas.pow2(63n), Lemmas.pow2(63n)),
      Nat.is_lt(Nat.add(i64_rank(a), i64_rank(b)), Lemmas.pow2(63n)),
      M.I64.MIN(), M.I64.MAX(), M.I64.add(a, b)) : M.I64}

law i64_sub_overflow_int:
  for +a: M.I64
  for +b: M.I64
  {M.I64.checked_sub(a, b) ==
    Laws.checked_value(M.I64, Laws.signed_out(Nat.add(i64_rank(a), Lemmas.pow2(63n)), i64_rank(b), Lemmas.pow2(63n)),
      M.I64.sub(a, b)) : Maybe<&2, M.I64>} &
  {M.I64.saturating_sub(a, b) ==
    Laws.saturated(M.I64, Laws.signed_out(Nat.add(i64_rank(a), Lemmas.pow2(63n)), i64_rank(b), Lemmas.pow2(63n)),
      Nat.is_lt(Nat.add(i64_rank(a), Lemmas.pow2(63n)), i64_rank(b)),
      M.I64.MIN(), M.I64.MAX(), M.I64.sub(a, b)) : M.I64}

law i64_divmod_int:
  for +a: M.I64
  for +b: M.I64
  {i64_rank(M.I64.div(a, b)) == Laws.quot_rank(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)) : Nat} &
  {i64_rank(M.I64.mod(a, b)) == Laws.rem_rank(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)) : Nat}

law i64_checked_divmod_int:
  for +a: M.I64
  for +b: M.I64
  {M.I64.checked_div(a, b) ==
    Laws.checked_value(M.I64, Laws.div_out(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)), M.I64.div(a, b)) : Maybe<&2, M.I64>} &
  {M.I64.checked_mod(a, b) ==
    Laws.checked_value(M.I64, Laws.div_out(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)), M.I64.mod(a, b)) : Maybe<&2, M.I64>}

law i64_mul_overflow_int:
  for +a: M.I64
  for +b: M.I64
  {M.I64.checked_mul(a, b) ==
    Laws.checked_value(M.I64, Laws.mul_out(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)), M.I64.mul(a, b)) : Maybe<&2, M.I64>} &
  {M.I64.saturating_mul(a, b) ==
    Laws.saturated(M.I64, Laws.mul_out(i64_rank(a), i64_rank(b), Lemmas.pow2(63n)),
      Bool.xor(Nat.is_lt(i64_rank(a), Lemmas.pow2(63n)), Nat.is_lt(i64_rank(b), Lemmas.pow2(63n))),
      M.I64.MIN(), M.I64.MAX(), M.I64.mul(a, b)) : M.I64}
