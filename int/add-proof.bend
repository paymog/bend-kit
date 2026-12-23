import Base
import ./int.bend as Int
import ./word-model.bend as M
import ./word-laws.bend as WL
import ./LAWS.bend as Laws
import ../lemmas/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# A carry occurs exactly when the reduced sum is less than the first operand.
def carry_test(c: Bool, +r: Nat, +a: Nat, +b: Nat, +m: Nat,
  hr: MNat.lt(r, m), hb: MNat.lt(b, m),
  +e: {Nat.add(r, Lemmas.scale(c, m)) == Nat.add(a, b) : Nat}) ->
  {Nat.is_lt(r, a) == Bool.not(Nat.is_lt(Nat.add(a, b), m)) : Bool}:
  match c:
    case False{}:
      +eq = Equal.trans(Nat, r, Nat.add(r, 0n), Nat.add(a, b), MNat.add_zero_sym(r), e)
      +lt = Lemmas.lt_rw(Nat.add(a, b), r, m, Equal.sym(Nat, r, Nat.add(a, b), eq), hr)
      %Equal.sym(Bool, Nat.is_lt(Nat.add(a, b), m), True{}, lt) :
        {Nat.is_lt(r, a) == Bool.not(_) : Bool}
      %Equal.sym(Nat, r, Nat.add(a, b), eq) : {Nat.is_lt(_, a) == False{} : Bool}
      MNat.not_lt_of_le(a, Nat.add(a, b), MNat.le_add_right(a, b))
    case True{}:
      +lt = MNat.lt_of_add_lt_add_right(r, a, m,
        Lemmas.lt_rw(Nat.add(r, m), Nat.add(a, b), Nat.add(a, m), e, MNat.add_lt_add_left(b, m, a, hb)))
      +le : MNat.le(m, Nat.add(a, b)) = (
        %e : MNat.le(m, _)
        MNat.le_add_left(m, r)
      )
      %Equal.sym(Bool, Nat.is_lt(Nat.add(a, b), m), False{}, MNat.not_lt_of_le(m, Nat.add(a, b), le)) :
        {Nat.is_lt(r, a) == Bool.not(_) : Bool}
      lt

def word_add_overflow(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Cmp.is_lt(Word.cmp(n, Word.add(n, a, b), a)) ==
    Bool.not(Nat.is_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), Lemmas.pow2(n))) : Bool}:
  +res = Word.add(n, a, b)
  %Equal.sym(Cmp, Word.cmp(n, res, a), Nat.cmp(Word.to_nat(n, res), Word.to_nat(n, a)),
    Lemmas.word_cmp_nat(n, res, a)) : {Cmp.is_lt(_) ==
    Bool.not(Nat.is_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), Lemmas.pow2(n))) : Bool}
  carry_test(Lemmas.carry(n, a, b, False{}), Word.to_nat(n, res), Word.to_nat(n, a), Word.to_nat(n, b),
    Lemmas.pow2(n), Lemmas.word_to_nat_lt(n, res), Lemmas.word_to_nat_lt(n, b), Lemmas.word_adc_nat(n, a, b, False{}))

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
        word_add_overflow(64n, x, y)) :
        {M.U64.checked_add(a, b) == Laws.checked_value(M.U64, _, M.U64.add(a, b)) : Maybe<&2, M.U64>} &
        {M.U64.saturating_add(a, b) == Bool.pick(M.U64, _, M.U64.MAX(), M.U64.add(a, b)) : M.U64}
      add_choice(f, w)

