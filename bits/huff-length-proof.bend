import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./huff-count-proof.bend as C

def lengths(xs: List<&2, B.Code>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{B.Code{s, k}, t}:
      Bool.and(U32.is_le(k, 16), lengths(t))

def and_assoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def and_true(a: Bool) -> {a == Bool.and(a, True{}) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def max_step(+a: U32, +b: U32) -> {U32.is_le(U32.max(a, b), 16) == Bool.and(U32.is_le(a, 16), U32.is_le(b, 16)) : Bool}:
  %L.u32_le_nat_sym(a, 16) : {U32.is_le(U32.max(a, b), 16) == Bool.and(_, U32.is_le(b, 16)) : Bool}
  %L.u32_le_nat_sym(b, 16) : {U32.is_le(U32.max(a, b), 16) == Bool.and(Nat.is_le(U32.to_nat(a), 16n), _) : Bool}
  %L.u32_le_nat_sym(U32.max(a, b), 16) : {_ == Bool.and(Nat.is_le(U32.to_nat(a), 16n), Nat.is_le(U32.to_nat(b), 16n)) : Bool}
  %L.u32_max_nat_sym(a, b) : {Nat.is_le(_, 16n) == Bool.and(Nat.is_le(U32.to_nat(a), 16n), Nat.is_le(U32.to_nat(b), 16n)) : Bool}
  N.max_le(U32.to_nat(a), U32.to_nat(b), 16n)

def max_exact(xs: List<&2, B.Code>, +m: U32) ->
    {U32.is_le(B.lens.max(xs, m), 16) == Bool.and(U32.is_le(m, 16), lengths(xs)) : Bool}:
  match xs:
    case Nil{}:
      and_true(U32.is_le(m, 16))
    case Con{B.Code{s, +k}, +t}:
      %and_assoc(U32.is_le(m, 16), U32.is_le(k, 16), lengths(t)) : {U32.is_le(B.lens.max(t, U32.max(m, k)), 16) == _ : Bool}
      %max_step(m, k) : {U32.is_le(B.lens.max(t, U32.max(m, k)), 16) == Bool.and(_, lengths(t)) : Bool}
      max_exact(t, U32.max(m, k))

def bounded(xs: List<&2, B.Code>, +h: {lengths(xs) == True{} : Bool}) -> C.bounded(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{B.Code{s, +k}, +t}:
      +ok = U32.is_le(k, 16)
      +rest = lengths(t)
      (N.lt_of_le_of_lt(U32.to_nat(k), 16n, 32n,
        (%L.u32_is_le_nat(k, 16) : {_ == True{} : Bool}; BoolProof.eq_true_of_and_left(ok, rest, h)), {==}),
        bounded(t, BoolProof.eq_true_of_and_right(ok, rest, h)))
