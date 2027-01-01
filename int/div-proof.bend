import Base
import ./int.bend as Int
import ./word-model.bend as M
import ./word-laws.bend as WL
import ./LAWS.bend as Laws
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./div-core-proof.bend as Core

def WL.u64_divmod_nat(a, b):
  match a b:
    case M.U64{+x} M.U64{+y}:
      Core.word_divmod_case(M.Int.is_zero(64n, y), 64n, x, y, Core.word_zero_test(64n, y))

def u32_div_zero(+a: U32) ->
  {U32.to_nat(U32.div(a, 0)) == Nat.div(U32.to_nat(a), U32.to_nat(0)) : Nat} &
  {U32.to_nat(U32.mod(a, 0)) == Nat.mod(U32.to_nat(a), U32.to_nat(0)) : Nat}:
  match a:
    case U32{w}:
      ({==}, {==})

def u32_divmod_case(zero: Bool, +a: U32, +b: U32, test: {zero == Nat.is_eq(U32.to_nat(b), 0n) : Bool}) ->
  {U32.to_nat(U32.div(a, b)) == Nat.div(U32.to_nat(a), U32.to_nat(b)) : Nat} &
  {U32.to_nat(U32.mod(a, b)) == Nat.mod(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match zero:
    case False{}:
      +h = Core.nonzero(U32.to_nat(b), Equal.sym(Bool, False{}, Nat.is_eq(U32.to_nat(b), 0n), test))
      (L.u32_div_nat(a, b, h), L.u32_mod_nat(a, b, h))
    case True{}:
      +bn = U32.to_nat(b)
      +eq = N.eq_of_is_eq(bn, 0n, Equal.sym(Bool, True{}, Nat.is_eq(bn, 0n), test))
      %Equal.sym(U32, b, 0, L.u32_to_nat_inj(b, 0, eq)) :
        {U32.to_nat(U32.div(a, _)) == Nat.div(U32.to_nat(a), U32.to_nat(_)) : Nat} &
        {U32.to_nat(U32.mod(a, _)) == Nat.mod(U32.to_nat(a), U32.to_nat(_)) : Nat}
      u32_div_zero(a)

def Laws.u8_divmod_nat(a, b):
  match a b:
    case Int.U8{x} Int.U8{+y}:
      u32_divmod_case(U32.is_zero(y), x, y, L.u32_is_eq_nat(y, 0))

def Laws.u16_divmod_nat(a, b):
  match a b:
    case Int.U16{x} Int.U16{+y}:
      u32_divmod_case(U32.is_zero(y), x, y, L.u32_is_eq_nat(y, 0))

def u64_option(z: Bool, w: Word(64n)) ->
  {M.U64.some(M.Int.checked(64n, (Bool.or(z, False{}), w))) ==
    Laws.checked_value(M.U64, z, M.U64{w}) : Maybe<&2, M.U64>}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def WL.u64_checked_divmod_nat(a, b):
  match a b:
    case M.U64{+x} M.U64{+y}:
      +a = {M.U64{x} : M.U64}
      +b = {M.U64{y} : M.U64}
      %Core.word_zero_test(64n, y) :
        {M.U64.checked_div(a, b) == Laws.checked_value(M.U64, _, M.U64.div(a, b)) : Maybe<&2, M.U64>} &
        {M.U64.checked_mod(a, b) == Laws.checked_value(M.U64, _, M.U64.mod(a, b)) : Maybe<&2, M.U64>}
      (u64_option(M.Int.is_zero(64n, y), M.Int.div(64n, False{}, x, y)),
        u64_option(M.Int.is_zero(64n, y), M.Int.mod(64n, False{}, x, y)))

def u8_option(z: Bool, w: U32) ->
  {Int.U8.some(Int.Nar.opt(z, w)) == Laws.checked_value(Int.U8, z, Int.U8{w}) : Maybe<&2, Int.U8>}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.u8_checked_divmod_nat(a, b):
  match a b:
    case Int.U8{+x} Int.U8{+y}:
      +a = {Int.U8{x} : Int.U8}
      +b = {Int.U8{y} : Int.U8}
      %L.u32_is_eq_nat(y, 0) :
        {Int.U8.checked_div(a, b) == Laws.checked_value(Int.U8, _, Int.U8.div(a, b)) : Maybe<&2, Int.U8>} &
        {Int.U8.checked_mod(a, b) == Laws.checked_value(Int.U8, _, Int.U8.mod(a, b)) : Maybe<&2, Int.U8>}
      (u8_option(U32.is_zero(y), U32.div(x, y)), u8_option(U32.is_zero(y), U32.mod(x, y)))

def u16_option(z: Bool, w: U32) ->
  {Int.U16.some(Int.Nar.opt(z, w)) == Laws.checked_value(Int.U16, z, Int.U16{w}) : Maybe<&2, Int.U16>}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.u16_checked_divmod_nat(a, b):
  match a b:
    case Int.U16{+x} Int.U16{+y}:
      +a = {Int.U16{x} : Int.U16}
      +b = {Int.U16{y} : Int.U16}
      %L.u32_is_eq_nat(y, 0) :
        {Int.U16.checked_div(a, b) == Laws.checked_value(Int.U16, _, Int.U16.div(a, b)) : Maybe<&2, Int.U16>} &
        {Int.U16.checked_mod(a, b) == Laws.checked_value(Int.U16, _, Int.U16.mod(a, b)) : Maybe<&2, Int.U16>}
      (u16_option(U32.is_zero(y), U32.div(x, y)), u16_option(U32.is_zero(y), U32.mod(x, y)))
