import Base
import ./regex.bend as R
import ./lead-bit-proof.bend as Bit
import ./bit-mask-proof.bend as Mask
import ./dfa-search-proof.bend as Search
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Row is Data:
  Row{pc: Nat, neg: Bool, items: List<&2, R.Item>, follow: U32, fin: Bool, end: Bool}

def packed(row: Row) -> R.Bit:
  Row{pc, neg, items, follow, fin, end} = row
  R.Bit{U32.shln(1, pc), neg, items, follow, fin, end}

def rows(xs: List<&2, Row>) -> List<&2, R.Bit>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      packed(h) <> rows(t)

def InRange(xs: List<&2, Row>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Row{pc, _, _, _, _, _}, tail}:
      +Sigma<N.lt(pc, 32n), _ => InRange(tail)>

def edge(+live: Bool, +c: U32, row: Row, acc: R.Bs) -> R.Bs:
  Row{_, neg, items, follow, fin, end} = row
  R.bits.char(live, c, neg, items, follow, fin, end, acc)

# Interpret the current word as a set of numbered consuming instructions.
def step(xs: List<&2, Row>, +cur: U32, +c: U32, acc: R.Bs) -> R.Bs:
  match xs:
    case Nil{}:
      acc
    case Con{Row{+pc, neg, items, follow, fin, end}, tail}:
      step(tail, cur, c, edge(Bit.bit(32n, pc, Bit.word(cur)), c, Row{pc, neg, items, follow, fin, end}, acc))

def packed.step(xs: List<&2, Row>, +cur: U32, +c: U32, +acc: R.Bs, fit: InRange(xs)) ->
    {R.bits.step(rows(xs), cur, c, acc) == step(xs, cur, c, acc) : R.Bs}:
  match xs:
    case Nil{}:
      {==}
    case Con{Row{+pc, +neg, +items, +follow, +fin, +end}, +tail}:
      (inside, rest) = fit
      %Equal.sym(Bool, U32.is_ne(U32.and(cur, U32.shln(1, pc)), 0), Bit.bit(32n, pc, Bit.word(cur)), Mask.live(cur, pc, inside)) :
        {R.bits.step(rows(tail), cur, c, R.bits.char(_, c, neg, items, follow, fin, end, acc)) ==
          step(tail, cur, c, edge(Bit.bit(32n, pc, Bit.word(cur)), c, Row{pc, neg, items, follow, fin, end}, acc)) : R.Bs}
      packed.step(tail, cur, c, edge(Bit.bit(32n, pc, Bit.word(cur)), c, Row{pc, neg, items, follow, fin, end}, acc), rest)

def row(+fuel: Nat, +prog: R.Trie<R.Inst>, +pc: U32, neg: Bool, items: List<&2, R.Item>) -> Row:
  +next = (pc + 1 : U32)
  +closure = R.eps(fuel, prog, next, False{}, False{})
  Row{U32.to_nat(pc), neg, items, R.Ew.mask(closure), R.Ew.hit(closure), R.Ew.hit(R.eps(fuel, prog, next, False{}, True{}))}

def generated(xs: List<&2, R.Inst>, +fuel: Nat, +prog: R.Trie<R.Inst>, +pc: U32) -> List<&2, Row>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{R.ISet{neg, items}, t}:
      row(fuel, prog, pc, neg, items) <> generated(t, fuel, prog, (pc + 1 : U32))
    case Con{_, t}:
      generated(t, fuel, prog, (pc + 1 : U32))

def rows.agree(xs: List<&2, R.Inst>, +fuel: Nat, +prog: R.Trie<R.Inst>, +pc: U32) ->
    {rows(generated(xs, fuel, prog, pc)) == R.bits.sets(xs, fuel, prog, pc) : List<&2, R.Bit>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.ISet{+neg, +items}, +t}:
      +next = (pc + 1 : U32)
      %rows.agree(t, fuel, prog, next) : {R.bits.set(fuel, prog, pc, neg, items) <> rows(generated(t, fuel, prog, next)) == R.bits.set(fuel, prog, pc, neg, items) <> _ : List<&2, R.Bit>}
      {==}
    case Con{R.IJmp{_}, t}:
      rows.agree(t, fuel, prog, (pc + 1 : U32))
    case Con{R.ISplit{_, _}, t}:
      rows.agree(t, fuel, prog, (pc + 1 : U32))
    case Con{R.ISave{_}, t}:
      rows.agree(t, fuel, prog, (pc + 1 : U32))
    case Con{R.IMatch{}, t}:
      rows.agree(t, fuel, prog, (pc + 1 : U32))
    case Con{R.IAssert{_}, t}:
      rows.agree(t, fuel, prog, (pc + 1 : U32))

def step.fit(+pc: U32, +len: Nat, fit: N.le(Nat.add(U32.to_nat(pc), 1n+len), 32n)) ->
    N.le(Nat.add(U32.to_nat((pc + 1 : U32)), len), 32n):
  +j = U32.to_nat(pc)
  +tail : N.le(1n+Nat.add(j, len), 32n) = (%N.add_succ(j, len) : N.le(_, 32n); fit)
  +small = N.le_trans(1n+j, 1n+Nat.add(j, len), 32n, N.succ_le_succ(j, Nat.add(j, len), N.le_add_right(j, len)), tail)
  +word = Packed.add_one_nat(pc, N.lt_of_le_of_lt(1n+j, 32n, L.pow2(32n), small, {==}))
  %Equal.sym(Nat, U32.to_nat((pc + 1 : U32)), 1n+j, word) : N.le(Nat.add(_, len), 32n)
  tail

def pc.fit(+pc: U32, +len: Nat, fit: N.le(Nat.add(U32.to_nat(pc), 1n+len), 32n)) -> N.lt(U32.to_nat(pc), 32n):
  +j = U32.to_nat(pc)
  +total = Nat.add(j, 1n+len)
  +bound : N.le(1n+j, total) = (%Equal.sym(Nat, total, 1n+Nat.add(j, len), N.add_succ(j, len)) : N.le(1n+j, _);
    N.succ_le_succ(j, Nat.add(j, len), N.le_add_right(j, len)))
  N.lt_of_lt_of_le(j, 1n+j, 32n, N.lt_succ_self(j), N.le_trans(1n+j, total, 32n, bound, fit))

def rows.fit(xs: List<&2, R.Inst>, +fuel: Nat, +prog: R.Trie<R.Inst>, +pc: U32, +fit: N.le(Nat.add(U32.to_nat(pc), List.length(&2, R.Inst, xs)), 32n)) ->
    InRange(generated(xs, fuel, prog, pc)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.ISet{_, _}, +t}:
      +len = List.length(&2, R.Inst, t)
      (pc.fit(pc, len, fit), rows.fit(t, fuel, prog, (pc + 1 : U32), step.fit(pc, len, fit)))
    case Con{R.IJmp{_}, +t}:
      rows.fit(t, fuel, prog, (pc + 1 : U32), step.fit(pc, List.length(&2, R.Inst, t), fit))
    case Con{R.ISplit{_, _}, +t}:
      rows.fit(t, fuel, prog, (pc + 1 : U32), step.fit(pc, List.length(&2, R.Inst, t), fit))
    case Con{R.ISave{_}, +t}:
      rows.fit(t, fuel, prog, (pc + 1 : U32), step.fit(pc, List.length(&2, R.Inst, t), fit))
    case Con{R.IMatch{}, +t}:
      rows.fit(t, fuel, prog, (pc + 1 : U32), step.fit(pc, List.length(&2, R.Inst, t), fit))
    case Con{R.IAssert{_}, +t}:
      rows.fit(t, fuel, prog, (pc + 1 : U32), step.fit(pc, List.length(&2, R.Inst, t), fit))

# The actual generated transition table interprets each mask as membership of
# its numbered consuming instruction, for every state, input scalar and accumulator.
def generated.step(+insts: List<&2, R.Inst>, +prog: R.Trie<R.Inst>, +fuel: Nat, +cur: U32, +c: U32, +acc: R.Bs, fit: N.le(List.length(&2, R.Inst, insts), 32n)) ->
    {R.bits.step(R.bits.sets(insts, fuel, prog, 0), cur, c, acc) == step(generated(insts, fuel, prog, 0), cur, c, acc) : R.Bs}:
  +xs = generated(insts, fuel, prog, 0)
  %rows.agree(insts, fuel, prog, 0) : {R.bits.step(_, cur, c, acc) == step(xs, cur, c, acc) : R.Bs}
  packed.step(xs, cur, c, acc, rows.fit(insts, fuel, prog, 0, fit))

def context(c: Maybe<&2, Char>) ->
    Search.SameContext(False{}, R.eps.context(Maybe.is_none(&2, Char, c)), c):
  match c:
    case None{}:
      {==}
    case Some{_}:
      {==}

# The compiled row uses the same closure as Pike at an actual text position.
def closure(+fuel: Nat, +prog: R.Trie<R.Inst>, +pc: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    tags: Search.TagsWith(2n, prog)) ->
    {R.eps(fuel, prog, pc, Maybe.is_none(&2, Char, prev), Maybe.is_none(&2, Char, next)) ==
      R.eps.pack(R.close(fuel, prog, 0, prev, next, R.Cl{[R.Th{pc, Nil{}}], R.TTip{}, Nil{}}), prog, R.Ew{0, False{}}) : R.Ew}:
  +p = R.eps.context(Maybe.is_none(&2, Char, prev))
  +q = R.eps.context(Maybe.is_none(&2, Char, next))
  +seed : R.Cl = R.Cl{[R.Th{pc, Nil{}}], R.TTip{}, Nil{}}
  Equal.cong(List<&2, R.Th>, R.Ew, ts => R.eps.pack(ts, prog, R.Ew{0, False{}}),
    R.close(fuel, prog, 0, p, q, seed), R.close(fuel, prog, 0, prev, next, seed),
    Search.close.with(fuel, False{}, prog, 0, p, prev, q, next, seed, tags, context(prev), context(next)))
