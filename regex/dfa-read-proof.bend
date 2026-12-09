import Base
import ./regex.bend as R
import ./dfa-cache-proof.bend as C
import ./dfa-table-proof.bend as Table
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Exactly the two tests and the destination subtraction used by DsRead.
def Decoded(edge: Table.Edge, +word: U32) -> Data:
  match edge:
    case Table.Cold{}:
      +Sigma<{U32.is_le(2, word) == False{} : Bool}, _ => {U32.is_eq(word, 1) == False{} : Bool}>
    case Table.Accept{}:
      +Sigma<{U32.is_le(2, word) == False{} : Bool}, _ => {U32.is_eq(word, 1) == True{} : Bool}>
    case Table.Step{+dst}:
      +Sigma<{U32.is_le(2, word) == True{} : Bool}, _ =>
      +Sigma<{U32.is_eq(word, 1) == False{} : Bool}, _ => {U32.sub(word, 2) == dst : U32}>>

def step.decode(+word: U32, +dst: U32, +sum: {U32.to_nat(word) == 2n+U32.to_nat(dst) : Nat}) -> Decoded(Table.Step{dst}, word):
  +a = U32.to_nat(dst)
  +w = U32.to_nat(word)
  +lo : N.le(2n, w) = (%Equal.sym(Nat, w, 2n+a, sum) : N.le(2n, _); N.le_add_right(2n, a))
  notone : {U32.is_eq(word, 1) == False{} : Bool} =
    (%Equal.sym(Bool, U32.is_eq(word, 1), Nat.is_eq(w, 1n), L.u32_is_eq_nat(word, 1)) : {_ == False{} : Bool};
      %Equal.sym(Nat, w, 2n+a, sum) : {Nat.is_eq(_, 1n) == False{} : Bool}; {==})
  (U.u32.le(2, word, lo), (notone, L.u32_to_nat_inj(U32.sub(word, 2), dst,
    Equal.trans(Nat, U32.to_nat(U32.sub(word, 2)), Nat.sub(w, 2n), a, L.u32_sub_nat(word, 2, lo),
      (%Equal.sym(Nat, w, 2n+a, sum) : {Nat.sub(_, 2n) == a : Nat}; N.add_sub_cancel_left(2n, a))))))

def step.word(+dst: U32, +n: U32, +limit: Nat, limit.eq: {limit == L.pow2(32n) : Nat},
    below: N.lt(U32.to_nat(dst), U32.to_nat(n)), room: N.lt(Nat.add(U32.to_nat(n), 2n), limit)) ->
    Decoded(Table.Step{dst}, Table.word(Table.Step{dst})):
  +a = U32.to_nat(dst)
  +b = U32.to_nat(n)
  +e = Table.word(Table.Step{dst})
  +small = N.lt_trans(Nat.add(a, 2n), Nat.add(b, 2n), limit, N.add_lt_add_right(a, b, 2n, below), room)
  step.decode(e, dst, Equal.trans(Nat, U32.to_nat(e), Nat.add(a, 2n), 2n+a,
    U.add.bounded(dst, 2, limit, limit.eq, small), N.add_comm(a, 2n)))

def decode.word(edge: Table.Edge, +a: T.Tree<R.Sk>, +n: U32, +row: U32, +step: R.Dt, +wb: Bool, +c: U32,
    +limit: Nat, eq: {limit == L.pow2(32n) : Nat}, room: N.lt(Nat.add(U32.to_nat(n), 2n), limit),
    means: Table.Means(edge, a, n, row, step, wb, c)) -> Decoded(edge, Table.word(edge)):
  match edge:
    case Table.Cold{}:
      ({==}, {==})
    case Table.Accept{}:
      ({==}, {==})
    case Table.Step{+dst}:
      (_, (_, (idx, _))) = means
      step.word(dst, n, limit, eq, C.slot.old(dst, n, idx), room)

def DecodedEntry(+a: T.Tree<R.Sk>, +n: U32, +row: U32, +step: R.Dt, +wb: Bool, +c: U32, +word: U32) -> Data:
  +Sigma<Table.Edge, edge => +Sigma<Table.Means(edge, a, n, row, step, wb, c), _ => Decoded(edge, word)>>

def decode(+a: T.Tree<R.Sk>, +n: U32, +row: U32, +step: R.Dt, +wb: Bool, +c: U32, +word: U32,
    +limit: Nat, eq: {limit == L.pow2(32n) : Nat}, room: N.lt(Nat.add(U32.to_nat(n), 2n), limit),
    entry: Table.Entry(a, n, row, step, wb, c, word)) -> DecodedEntry(a, n, row, step, wb, c, word):
  (+edge, (stored, +means)) = entry
  (edge, (means, (%stored : Decoded(edge, _); decode.word(edge, a, n, row, step, wb, c, limit, eq, room, means))))
