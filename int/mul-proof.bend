import Base
import ./int.bend as Int
import ./word-model.bend as M
import ./word-laws.bend as WL
import ./LAWS.bend as Laws
import ./add-proof.bend as Add
import ./mul-core-proof.bend as Core
import ../lemmas/lemmas.bend as L

def WL.u64_mul_overflow_nat(a, b):
  match a b:
    case M.U64{+x} M.U64{+y}:
      +a = {M.U64{x} : M.U64}
      +b = {M.U64{y} : M.U64}
      +w = Word.mul(64n, x, y)
      +f = Bool.or(Bool.and(Bool.not(M.Int.is_zero(64n, y)),
        Bool.not(M.Int.is_eq(64n, M.Int.div(64n, False{}, w, y), x))), False{})
      +product = Nat.mul(M.U64.to_nat(a), M.U64.to_nat(b))
      +m = L.pow2(64n)
      %Add.add_overflow_wrap(product, Nat.mul(Word.to_nat(64n, x), Word.to_nat(64n, y)), m, f,
        {==}, Core.mul_overflow(64n, x, y)) :
        {M.U64.checked_mul(a, b) == Laws.checked_value(M.U64, _, M.U64.mul(a, b)) : Maybe<&2, M.U64>} &
        {M.U64.saturating_mul(a, b) == Bool.pick(M.U64, _, M.U64.MAX(), M.U64.mul(a, b)) : M.U64}
      Add.add_choice(f, w)
