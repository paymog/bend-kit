import Base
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
