import Base
import ./regex.bend as R
import ./dfa-init-proof.bend as Init
import ./dfa-cache-proof.bend as C
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# An idle id always names a frontier with no pending threads.
def Rows(+states: T.Tree<R.Sk>) -> Data:
  +Sigma<{T.read(R.Sk, states, 0) == Init.idle(0) : R.Sk}, _ =>
  +Sigma<{T.read(R.Sk, states, 1) == Init.idle(1) : R.Sk}, _ =>
    {T.read(R.Sk, states, 2) == Init.idle(2) : R.Sk}>>

def read.at(j: Nat, +i: U32, +states: T.Tree<R.Sk>, rows: Rows(states),
    from: {U32.to_nat(i) == j : Nat}, small: N.lt(j, 3n)) -> {T.read(R.Sk, states, i) == Init.idle(i) : R.Sk}:
  match j:
    case 0n:
      (eq, _) = rows
      %Equal.sym(U32, i, 0, L.u32_to_nat_inj(i, 0, from)) : {T.read(R.Sk, states, _) == Init.idle(_) : R.Sk}
      eq
    case 1n:
      (_, (eq, _)) = rows
      %Equal.sym(U32, i, 1, L.u32_to_nat_inj(i, 1, from)) : {T.read(R.Sk, states, _) == Init.idle(_) : R.Sk}
      eq
    case 2n:
      (_, (_, eq)) = rows
      %Equal.sym(U32, i, 2, L.u32_to_nat_inj(i, 2, from)) : {T.read(R.Sk, states, _) == Init.idle(_) : R.Sk}
      eq
    case 3n+k:
      Empty.absurd({T.read(R.Sk, states, i) == Init.idle(i) : R.Sk}, N.lt_zero(k)(small))

def read(+i: U32, +states: T.Tree<R.Sk>, rows: Rows(states), small: N.lt(U32.to_nat(i), 3n)) ->
    {T.read(R.Sk, states, i) == Init.idle(i) : R.Sk}:
  read.at(U32.to_nat(i), i, states, rows, {==}, small)

def initial(+d: Nat, +hd: N.lt(d, 32n), +h: N.lt(2n, L.pow2(d))) -> Rows(Init.initial(d)):
  (Init.idle.read0(d, hd, h), (Init.idle.read1(d, hd, h), Init.idle.read2(d)))

def preserve.at(+i: U32, +a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32,
    count: N.le(3n, U32.to_nat(n)), small: N.lt(U32.to_nat(i), 3n), frame: C.ReadFrame(a, b, n),
    eq: {T.read(R.Sk, a, i) == Init.idle(i) : R.Sk}) -> {T.read(R.Sk, b, i) == Init.idle(i) : R.Sk}:
  Equal.trans(R.Sk, T.read(R.Sk, b, i), T.read(R.Sk, a, i), Init.idle(i),
    C.frame.read(a, b, n, i, N.lt_of_lt_of_le(U32.to_nat(i), 3n, U32.to_nat(n), small, count), frame), eq)

def preserve(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32,
    +count: N.le(3n, U32.to_nat(n)), +frame: C.ReadFrame(a, b, n), old: Rows(a)) -> Rows(b):
  (a0, (a1, a2)) = old
  (preserve.at(0, a, b, n, count, {==}, frame, a0),
    (preserve.at(1, a, b, n, count, {==}, frame, a1), preserve.at(2, a, b, n, count, {==}, frame, a2)))
