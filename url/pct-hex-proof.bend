import Base
import ./url.bend as Url
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

import bend-mathlib@0.8.0.0/bool.bend as B
def digit.nat(n: Nat, h: N.lt(n, 16n)) -> {Url.unhex(Url.hexn(U32.from_nat(n))) == Some{U32.from_nat(n)} : Maybe<&2, U32>}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n: {==}
    case 13n: {==}
    case 14n: {==}
    case 15n: {==}
    case 16n+k:
      Empty.absurd({Url.unhex(Url.hexn(U32.from_nat(16n+k))) == Some{U32.from_nat(16n+k)} : Maybe<&2, U32>}, N.lt_zero(k)(h))

def digit(+d: U32, h: N.lt(U32.to_nat(d), 16n)) -> {Url.unhex(Url.hexn(d)) == Some{d} : Maybe<&2, U32>}:
  %L.u32_from_to_nat(d) : {Url.unhex(Url.hexn(_)) == Some{_} : Maybe<&2, U32>}
  digit.nat(U32.to_nat(d), h)

def quo(+n: Nat, +q: Nat, +r: Nat, b: Bool, test: {Nat.is_lt(q, 16n) == b : Bool}, count: {Nat.add(Nat.mul(q, 16n), r) == n : Nat}, h: N.lt(n, 256n)) ->
  {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}:
      +ge = N.le_of_not_lt(q, 16n, test)
      +mul : N.le(256n, Nat.mul(q, 16n)) = N.mul_le_mul_right(16n, q, 16n, ge)
      +le : N.le(256n, n) = (%count : N.le(256n, _); N.le_trans(256n, Nat.mul(q, 16n), Nat.add(Nat.mul(q, 16n), r), mul, N.le_add_right(Nat.mul(q, 16n), r)))
      Empty.absurd({False{} == True{} : Bool}, B.true_ne_false(Equal.trans(Bool, True{}, Nat.is_lt(n, 256n), False{},
        Equal.sym(Bool, Nat.is_lt(n, 256n), True{}, h), N.not_lt_of_le(256n, n, le))))

def hi(+c: U32, h: N.lt(U32.to_nat(c), 256n)) -> N.lt(U32.to_nat(Url.hexhi(c)), 16n):
  +n = U32.to_nat(c)
  %Equal.sym(Nat, U32.to_nat(Url.hexhi(c)), Nat.div(n, 16n), L.u32_div_nat(c, 16, {==})) : N.lt(_, 16n)
  quo(n, Nat.div(n, 16n), Nat.mod(n, 16n), Nat.is_lt(Nat.div(n, 16n), 16n), {==}, N.div_mod_eq(n, 15n), h)
def lo(+c: U32) -> N.lt(U32.to_nat(Url.hexlo(c)), 16n):
  %Equal.sym(Nat, U32.to_nat(Url.hexlo(c)), Nat.mod(U32.to_nat(c), 16n), L.u32_mod_nat(c, 16, {==})) : N.lt(_, 16n)
  N.mod_lt(U32.to_nat(c), 15n)

def recombine(+c: U32) -> {U32.add(U32.mul(Url.hexhi(c), 16), Url.hexlo(c)) == c : U32}:
  L.u32_div_mul_add_mod(c, 16, {==})
