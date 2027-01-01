import Base
import ./int.bend as Int
import ./word-model.bend as M
import ./word-laws.bend as WL
import ./LAWS.bend as Laws
import ./carry-proof.bend as Carry
import ../lemmas/lemmas.bend as Lemmas

def add_choice(ov: Bool, +w: Word(64n)) ->
  {M.U64.some(M.Int.checked(64n, (ov, w))) ==
    Laws.checked_value(M.U64, ov, M.U64{w}) : Maybe<&2, M.U64>} &
  {M.U64{M.Int.saturate(64n, False{}, False{}, (ov, w))} ==
    Bool.pick(M.U64, ov, M.U64.MAX(), M.U64{w}) : M.U64}:
  match ov:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def add_overflow_wrap(+a: Nat, +b: Nat, +limit: Nat, +f: Bool,
  same: {a == b : Nat},
  e: {f == Bool.not(Nat.is_lt(b, limit)) : Bool}) -> {f == Bool.not(Nat.is_lt(a, limit)) : Bool}:
  %Equal.sym(Nat, a, b, same) : {f == Bool.not(Nat.is_lt(_, limit)) : Bool}
  e

def WL.u64_add_overflow_nat(a, b):
  match a b:
    case M.U64{+x} M.U64{+y}:
      +a = {M.U64{x} : M.U64}
      +b = {M.U64{y} : M.U64}
      +w = Word.add(64n, x, y)
      +f = Cmp.is_lt(Word.cmp(64n, w, x))
      +sum = Nat.add(M.U64.to_nat(a), M.U64.to_nat(b))
      +m = Lemmas.pow2(64n)
      %add_overflow_wrap(sum, Nat.add(Word.to_nat(64n, x), Word.to_nat(64n, y)), m, f, {==},
        Carry.word_add_overflow(64n, x, y)) :
        {M.U64.checked_add(a, b) == Laws.checked_value(M.U64, _, M.U64.add(a, b)) : Maybe<&2, M.U64>} &
        {M.U64.saturating_add(a, b) == Bool.pick(M.U64, _, M.U64.MAX(), M.U64.add(a, b)) : M.U64}
      add_choice(f, w)

