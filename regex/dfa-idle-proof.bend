import Base
import ./regex.bend as R
import ./dfa-init-proof.bend as Init
import ./dfa-cache-proof.bend as C
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# An idle id always names a frontier with no pending threads.
def Rows(+states: T.Tree<R.Sk>) -> Type:
  @+i:U32 -> N.lt(U32.to_nat(i), 3n) -> {T.read(R.Sk, states, i) == Init.idle(i) : R.Sk}

def initial.at(j: Nat, +i: U32, +d: Nat, hd: N.lt(d, 32n), h: N.lt(2n, L.pow2(d)),
    from: {U32.to_nat(i) == j : Nat}, small: N.lt(j, 3n)) -> {T.read(R.Sk, Init.initial(d), i) == Init.idle(i) : R.Sk}:
  match j:
    case 0n:
      %Equal.sym(U32, i, 0, L.u32_to_nat_inj(i, 0, from)) : {T.read(R.Sk, Init.initial(d), _) == Init.idle(_) : R.Sk}
      Init.idle.read0(d, hd, h)
    case 1n:
      %Equal.sym(U32, i, 1, L.u32_to_nat_inj(i, 1, from)) : {T.read(R.Sk, Init.initial(d), _) == Init.idle(_) : R.Sk}
      Init.idle.read1(d, hd, h)
    case 2n:
      %Equal.sym(U32, i, 2, L.u32_to_nat_inj(i, 2, from)) : {T.read(R.Sk, Init.initial(d), _) == Init.idle(_) : R.Sk}
      Init.idle.read2(d)
    case 3n+k:
      Empty.absurd({T.read(R.Sk, Init.initial(d), i) == Init.idle(i) : R.Sk}, N.lt_zero(k)(small))

def initial(+d: Nat, hd: N.lt(d, 32n), h: N.lt(2n, L.pow2(d))) -> Rows(Init.initial(d)):
  +i => small => initial.at(U32.to_nat(i), i, d, hd, h, {==}, small)

def preserve(+a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>, +n: U32,
    count: N.le(3n, U32.to_nat(n)), frame: C.ReadFrame(a, b, n), old: Rows(a)) -> Rows(b):
  +i => +small =>
    Equal.trans(R.Sk, T.read(R.Sk, b, i), T.read(R.Sk, a, i), Init.idle(i),
      C.frame.read(a, b, n, i, N.lt_of_lt_of_le(U32.to_nat(i), 3n, U32.to_nat(n), small, count), frame), old(i, small))
