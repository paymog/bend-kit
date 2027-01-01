import Base
import ./crdt.bend as Crdt
import ./LAWS.bend as Laws
import ./counter-arithmetic-proof.bend as Arith
import ../lemmas/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def none(s: List<&2, U32>) -> {Crdt.GCounter.value.go(s, None{}) == None{} : Maybe<&2, U32>}:
  match s:
    case Nil{}:
      {==}
    case Con{c, t}:
      none(t)

def Next(+t: List<&2, U32>, +lim: Nat) -> Type:
  @a: U32 -> {Laws.value_nat(Crdt.GCounter.value.go(t, Some{a})) == Laws.sum_expected(Nat.add(U32.to_nat(a), Crdt.GCounter.value_exact(t)), lim) : Maybe<&2, Nat>}

def step(fits: Bool, +t: List<&2, U32>, +a: U32, +c: U32, +lim: Nat, width: {Lemmas.pow2(32n) == lim : Nat}, h: {Nat.is_lt(Arith.sum(a, c), lim) == fits : Bool}, next: Next(t, lim)) ->
    {Laws.value_nat(Crdt.GCounter.value.go(t, Bool.pick(Maybe<&2, U32>, fits, Some{U32.add(a, c)}, None{}))) ==
      Laws.sum_expected(Nat.add(Arith.sum(a, c), Crdt.GCounter.value_exact(t)), lim) : Maybe<&2, Nat>}:
  match fits:
    case True{}:
      %Arith.exact(a, c, lim, width, h) :
        {Laws.value_nat(Crdt.GCounter.value.go(t, Some{U32.add(a, c)})) == Laws.sum_expected(Nat.add(_, Crdt.GCounter.value_exact(t)), lim) : Maybe<&2, Nat>}
      next(U32.add(a, c))
    case False{}:
      +pre = Arith.sum(a, c)
      +after = Nat.add(pre, Crdt.GCounter.value_exact(t))
      +oflow = MNat.le_trans(lim, pre, after, MNat.le_of_not_lt(pre, lim, h), MNat.le_add_right(pre, Crdt.GCounter.value_exact(t)))
      %Equal.sym(Bool, Nat.is_lt(after, lim), False{}, MNat.not_lt_of_le(lim, after, oflow)) :
        {Laws.value_nat(Crdt.GCounter.value.go(t, None{})) == Laws.checked(_, after) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, U32>, Crdt.GCounter.value.go(t, None{}), None{}, none(t)) : {Laws.value_nat(_) == None{} : Maybe<&2, Nat>}
      {==}

def prepend(+t: List<&2, U32>, +a: U32, +c: U32, +lim: Nat, +width: {Lemmas.pow2(32n) == lim : Nat}, next: Next(t, lim)) ->
    {Laws.value_nat(Crdt.GCounter.value.go(t, Crdt.GCounter.add(Some{a}, c))) ==
      Laws.sum_expected(Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(c), Crdt.GCounter.value_exact(t))), lim) : Maybe<&2, Nat>}:
  +fits = Nat.is_lt(Arith.sum(a, c), lim)
  %Equal.sym(Bool, U32.is_le(a, U32.add(a, c)), fits, Arith.add_guard(fits, a, c, lim, width, {==})) :
    {Laws.value_nat(Crdt.GCounter.value.go(t, Bool.pick(Maybe<&2, U32>, _, Some{U32.add(a, c)}, None{}))) ==
      Laws.sum_expected(Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(c), Crdt.GCounter.value_exact(t))), lim) : Maybe<&2, Nat>}
  %MNat.add_assoc(U32.to_nat(a), U32.to_nat(c), Crdt.GCounter.value_exact(t)) :
    {Laws.value_nat(Crdt.GCounter.value.go(t, Bool.pick(Maybe<&2, U32>, fits, Some{U32.add(a, c)}, None{}))) == Laws.sum_expected(_, lim) : Maybe<&2, Nat>}
  step(fits, t, a, c, lim, width, {==}, next)

def acc(s: List<&2, U32>, +a: U32, +lim: Nat, +width: {Lemmas.pow2(32n) == lim : Nat}) ->
    {Laws.value_nat(Crdt.GCounter.value.go(s, Some{a})) == Laws.sum_expected(Nat.add(U32.to_nat(a), Crdt.GCounter.value_exact(s)), lim) : Maybe<&2, Nat>}:
  match s:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), MNat.add_zero(U32.to_nat(a))) :
        {Some{U32.to_nat(a)} == Laws.sum_expected(_, lim) : Maybe<&2, Nat>}
      %Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), lim), True{}, Arith.word_fits(a, lim, width)) :
        {Some{U32.to_nat(a)} == Laws.checked(_, U32.to_nat(a)) : Maybe<&2, Nat>}
      {==}
    case Con{c, +t}:
      prepend(t, a, c, lim, width, b => acc(t, b, lim, width))

def counts(-K: Data, s: Crdt.KCounter<K>) -> List<&2, U32>:
  match s:
    case Crdt.KNil{}:
      Nil{}
    case Crdt.KCon{k, c, r}:
      Con{c, counts(K, r)}

def k_acc(-K: Data, s: Crdt.KCounter<K>, m: Maybe<&2, U32>) ->
    {Crdt.KCounter.value.go(K, s, m) == Crdt.GCounter.value.go(counts(K, s), m) : Maybe<&2, U32>}:
  match s:
    case Crdt.KNil{}:
      {==}
    case Crdt.KCon{k, c, r}:
      k_acc(K, r, Crdt.GCounter.add(m, c))

def k_exact_sum(-K: Data, s: Crdt.KCounter<K>) -> {Crdt.KCounter.value_exact(K, s) == Crdt.GCounter.value_exact(counts(K, s)) : Nat}:
  match s:
    case Crdt.KNil{}:
      {==}
    case Crdt.KCon{k, +c, +r}:
      %k_exact_sum(K, r) : {Nat.add(U32.to_nat(c), Crdt.KCounter.value_exact(K, r)) == Nat.add(U32.to_nat(c), _) : Nat}
      {==}

def k_value(-K: Data, +s: Crdt.KCounter<K>, +lim: Nat, width: {Lemmas.pow2(32n) == lim : Nat}) ->
    {Laws.value_nat(Crdt.KCounter.value(K, s)) == Laws.sum_expected(Crdt.KCounter.value_exact(K, s), lim) : Maybe<&2, Nat>}:
  +r = counts(K, s)
  %Equal.sym(Maybe<&2, U32>, Crdt.KCounter.value(K, s), Crdt.GCounter.value(r), k_acc(K, s, Some{0})) :
    {Laws.value_nat(_) == Laws.sum_expected(Crdt.KCounter.value_exact(K, s), lim) : Maybe<&2, Nat>}
  %Equal.sym(Nat, Crdt.KCounter.value_exact(K, s), Crdt.GCounter.value_exact(r), k_exact_sum(K, s)) :
    {Laws.value_nat(Crdt.GCounter.value(r)) == Laws.sum_expected(_, lim) : Maybe<&2, Nat>}
  acc(r, 0, lim, width)

def pn_diff(negative: Bool, +a: U32, +b: U32, e: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == negative : Bool}) ->
    {Laws.pn_value_nat(Some{Crdt.PNCounter.value.diff(negative, a, b)}) ==
      Some{Crdt.PNCounter.value_exact.diff(negative, U32.to_nat(a), U32.to_nat(b))} : Maybe<&1, Bool & Nat>}:
  match negative:
    case True{}:
      %Lemmas.u32_sub_nat(b, a, MNat.le_of_lt(U32.to_nat(a), U32.to_nat(b), e)) :
        {Some{(True{}, U32.to_nat(U32.sub(b, a)))} == Some{(True{}, _)} : Maybe<&1, Bool & Nat>}
      {==}
    case False{}:
      %Lemmas.u32_sub_nat(a, b, MNat.le_of_not_lt(U32.to_nat(a), U32.to_nat(b), e)) :
        {Some{(False{}, U32.to_nat(U32.sub(a, b)))} == Some{(False{}, _)} : Maybe<&1, Bool & Nat>}
      {==}

def pn_totals(p: Maybe<&2, U32>, n: Maybe<&2, U32>) ->
    {Laws.pn_value_nat(Crdt.PNCounter.value.totals(p, n)) == Laws.pn_sum(Laws.value_nat(p), Laws.value_nat(n)) : Maybe<&1, Bool & Nat>}:
  match p n:
    case Some{+a} Some{+b}:
      +neg = Nat.is_lt(U32.to_nat(a), U32.to_nat(b))
      %Equal.sym(Bool, U32.is_lt(a, b), neg, Lemmas.u32_is_lt_nat(a, b)) :
        {Laws.pn_value_nat(Some{Crdt.PNCounter.value.diff(_, a, b)}) ==
          Some{Crdt.PNCounter.value_exact.diff(neg, U32.to_nat(a), U32.to_nat(b))} : Maybe<&1, Bool & Nat>}
      pn_diff(neg, a, b, {==})
    case Some{a} None{}:
      {==}
    case None{} Some{b}:
      {==}
    case None{} None{}:
      {==}
