import Base
import ./crdt.bend as Crdt
import ./LAWS.bend as Laws
import ./counter-arithmetic-proof.bend as Arith
import ../lemmas/lemmas.bend as Lemmas

# Inserting past the end adds one count, not one count per padded entry.
def pad_at(i: Nat, j: Nat) ->
    {U32.to_nat(Crdt.GCounter.get(Crdt.GCounter.pad(i), j)) == Bool.pick(Nat, Nat.is_eq(i, j), 1n, 0n) : Nat}:
  match i j:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      pad_at(p, q)

def pad(+i: Nat, +j: Nat, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat}) ->
    {Laws.count_at(Some{Crdt.GCounter.pad(i)}, j) == Laws.inc_expected(0, 0, Nat.is_eq(i, j), limit) : Maybe<&2, Nat>}:
  %Equal.sym(Bool, Nat.is_lt(1n, limit), True{}, Arith.word_fits(1, limit, width)) :
    {Some{U32.to_nat(Crdt.GCounter.get(Crdt.GCounter.pad(i), j))} == Laws.checked(_, Bool.pick(Nat, Nat.is_eq(i, j), 1n, 0n)) : Maybe<&2, Nat>}
  Equal.cong(Nat, Maybe<&2, Nat>, v => Some{v}, U32.to_nat(Crdt.GCounter.get(Crdt.GCounter.pad(i), j)), Bool.pick(Nat, Nat.is_eq(i, j), 1n, 0n), pad_at(i, j))

def head(fits: Bool, j: Nat, +c: U32, +r: List<&2, U32>, +limit: Nat, width: {Lemmas.pow2(32n) == limit : Nat}, h: {Nat.is_lt(1n+U32.to_nat(c), limit) == fits : Bool}) ->
    {Laws.count_at(Crdt.GCounter.inc.at(fits, U32.inc(c), r), j) ==
      Laws.checked(fits, Bool.pick(Nat, Nat.is_eq(0n, j), 1n+U32.to_nat(Crdt.GCounter.get(Con{c, r}, j)), U32.to_nat(Crdt.GCounter.get(Con{c, r}, j)))) : Maybe<&2, Nat>}:
  match fits j:
    case False{} _:
      {==}
    case True{} 0n:
      Equal.cong(Nat, Maybe<&2, Nat>, v => Some{v}, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), Arith.inc_exact(c, limit, width, h))
    case True{} 1n+p:
      {==}

def head_at(+c: U32, +r: List<&2, U32>, +j: Nat, +limit: Nat, +width: {Lemmas.pow2(32n) == limit : Nat}) ->
    {Laws.count_at(Crdt.GCounter.inc(Con{c, r}, 0n), j) ==
      Laws.inc_expected(c, Crdt.GCounter.get(Con{c, r}, j), Nat.is_eq(0n, j), limit) : Maybe<&2, Nat>}:
  +fits = Nat.is_lt(1n+U32.to_nat(c), limit)
  %Equal.sym(Bool, U32.is_lt(c, U32.inc(c)), fits, Arith.inc_guard(fits, c, limit, width, {==})) :
    {Laws.count_at(Crdt.GCounter.inc.at(_, U32.inc(c), r), j) == Laws.inc_expected(c, Crdt.GCounter.get(Con{c, r}, j), Nat.is_eq(0n, j), limit) : Maybe<&2, Nat>}
  head(fits, j, c, r, limit, width, {==})

def keep(m: Maybe<&2, Nat>, old: Nat) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      Some{old}

def cons_at(m: Maybe<&2, List<&2, U32>>, j: Nat, +c: U32) ->
    {Laws.count_at(Crdt.GCounter.cons(c, m), 1n+j) == Laws.count_at(m, j) : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{r}:
      {==}

def cons_head(m: Maybe<&2, List<&2, U32>>, +c: U32) ->
    {Laws.count_at(Crdt.GCounter.cons(c, m), 0n) == keep(Laws.count_at(m, 0n), U32.to_nat(c)) : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{r}:
      {==}

def keep_checked(fits: Bool, n: Nat, +old: Nat) -> {keep(Laws.checked(fits, n), old) == Laws.checked(fits, old) : Maybe<&2, Nat>}:
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

def keep_expected(+x: U32, +y: U32, +same: Bool, +old: Nat, +lim: Nat) ->
    {keep(Laws.inc_expected(x, y, same, lim), old) == Laws.checked(Nat.is_lt(1n+U32.to_nat(x), lim), old) : Maybe<&2, Nat>}:
  keep_checked(Nat.is_lt(1n+U32.to_nat(x), lim), Bool.pick(Nat, same, 1n+U32.to_nat(y), U32.to_nat(y)), old)

def inc(s: List<&2, U32>, i: Nat, j: Nat, +lim: Nat, +width: {Lemmas.pow2(32n) == lim : Nat}) ->
    {Laws.count_at(Crdt.GCounter.inc(s, i), j) == Laws.inc_expected(Crdt.GCounter.get(s, i), Crdt.GCounter.get(s, j), Nat.is_eq(i, j), lim) : Maybe<&2, Nat>}:
  match s i j:
    case Nil{} _ _:
      pad(i, j, lim, width)
    case Con{+c, +r} 0n _:
      head_at(c, r, j, lim, width)
    case Con{+c, +r} 1n+ +p 0n:
      +m = Crdt.GCounter.inc(r, p)
      +x = Crdt.GCounter.get(r, p)
      %Equal.sym(Maybe<&2, Nat>, Laws.count_at(Crdt.GCounter.cons(c, m), 0n), keep(Laws.count_at(m, 0n), U32.to_nat(c)), cons_head(m, c)) :
        {_ == Laws.inc_expected(x, c, False{}, lim) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, Laws.count_at(m, 0n), Laws.inc_expected(x, Crdt.GCounter.get(r, 0n), Nat.is_eq(p, 0n), lim), inc(r, p, 0n, lim, width)) :
        {keep(_, U32.to_nat(c)) == Laws.inc_expected(x, c, False{}, lim) : Maybe<&2, Nat>}
      keep_expected(x, Crdt.GCounter.get(r, 0n), Nat.is_eq(p, 0n), U32.to_nat(c), lim)
    case Con{+c, +r} 1n+ +p 1n+ +q:
      +m = Crdt.GCounter.inc(r, p)
      %Equal.sym(Maybe<&2, Nat>, Laws.count_at(Crdt.GCounter.cons(c, m), 1n+q), Laws.count_at(m, q), cons_at(m, q, c)) :
        {_ == Laws.inc_expected(Crdt.GCounter.get(r, p), Crdt.GCounter.get(r, q), Nat.is_eq(p, q), lim) : Maybe<&2, Nat>}
      inc(r, p, q, lim, width)

def pn.pos(m: Maybe<&2, List<&2, U32>>, +n: List<&2, U32>, +j: Nat) ->
    {Laws.pn_seen(False{}, Crdt.PNCounter.make(m, Some{n}), j) == Laws.pn_expected(Laws.count_at(m, j), n) : Maybe<&1, Nat & List<&2, U32>>}:
  match m:
    case None{}:
      {==}
    case Some{p}:
      {==}

def pn.neg(m: Maybe<&2, List<&2, U32>>, +p: List<&2, U32>, +j: Nat) ->
    {Laws.pn_seen(True{}, Crdt.PNCounter.make(Some{p}, m), j) == Laws.pn_expected(Laws.count_at(m, j), p) : Maybe<&1, Nat & List<&2, U32>>}:
  match m:
    case None{}:
      {==}
    case Some{n}:
      {==}
