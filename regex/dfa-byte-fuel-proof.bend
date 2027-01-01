import Base
import ./regex.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

# DbLearn needs one extra round to unpack the real buffer from DzbL. The
# budget reserves that round (and a terminal round) before it can learn.
def overhead(mode: R.Db) -> Nat:
  match mode:
    case R.DbSkip{}:
      6n
    case R.DbSkipped{}:
      5n
    case R.DbKind{}:
      4n
    case R.DbPrime{}:
      4n
    case R.DbRead{}:
      3n
    case R.DbLearn{}:
      2n
    case _:
      1n

def base(n: Nat) -> Nat:
  Nat.mul(n, 6n)

def cost(+n: Nat, phase: Nat) -> Nat:
  Nat.add(base(n), phase)

def base.le(+n: Nat, +m: Nat, order: N.le(n, m)) -> N.le(base(n), base(m)):
  match n m:
    case 0n _:
      N.zero_le(base(m))
    case 1n+_ 0n:
      Empty.absurd(N.le(base(n), 0n), N.lt_zero(m)(order))
    case 1n+ +p 1n+ +q:
      base.le(p, q, order)

# Without consuming input, only a move to a strictly cheaper round is legal.
def stay(+n: Nat, +old: Nat, +next: Nat, +f: Nat, cheaper: N.le(1n+next, old), before: N.le(cost(n, old), 1n+f)) -> N.le(cost(n, next), f):
  +have = N.le_trans(Nat.add(base(n), 1n+next), cost(n, old), 1n+f,
    N.add_le_add_left(1n+next, old, base(n), cheaper), before)
  %N.add_succ(base(n), next) : N.le(_, 1n+f)
  have

# Advancing by at least one byte replenishes all six phase slots.
def move(+n: Nat, +m: Nat, +old: Nat, +next: Nat, +f: Nat, crossed: N.le(1n+n, m), next.fit: N.le(next, 6n),
    before: N.le(cost(m, 1n+old), 1n+f)) -> N.le(cost(n, next), f):
  +b = base(n)
  +end = base(m)
  +smaller = N.le_trans(cost(n, next), cost(n, 6n), end,
    N.add_le_add_left(next, 6n, b, next.fit),
    (%N.add_comm(6n, b) : N.le(_, end); base.le(1n+n, m, crossed)))
  +bound = N.le_trans(cost(n, next), end, Nat.add(end, old), smaller, N.le_add_right(end, old))
  +have : N.le(Nat.add(end, old), f) = (%N.add_succ(end, old) : N.le(_, 1n+f); before)
  N.le_trans(cost(n, next), Nat.add(end, old), f, bound, have)

def start(+n: Nat, +phase: Nat, small: N.le(phase, 16n)) -> N.le(cost(n, phase), Nat.add(Nat.mul(6n, n), 16n)):
  %N.mul_comm(n, 6n) : N.le(cost(n, phase), Nat.add(_, 16n))
  N.add_le_add_left(phase, 16n, base(n), small)

def remaining(+len: U32, +i: U32) -> Nat:
  Nat.sub(U32.to_nat(len), U32.to_nat(i))

def remaining.shrinks(+len: Nat, +i: Nat, +j: Nat, ordered: N.lt(i, j), within: N.le(j, len)) ->
    N.le(1n+Nat.sub(len, j), Nat.sub(len, i)):
  match len i j:
    case _ _ 0n:
      Empty.absurd(N.le(1n+Nat.sub(len, 0n), Nat.sub(len, i)), N.lt_zero(i)(ordered))
    case 0n _ 1n+_:
      Empty.absurd(N.le(1n, Nat.sub(0n, i)), N.lt_zero(0n)(within))
    case 1n+ +n 0n 1n+ +q:
      N.succ_le_succ(Nat.sub(n, q), n, N.sub_le(n, q))
    case 1n+ +n 1n+ +p 1n+ +q:
      remaining.shrinks(n, p, q, ordered, within)

def packed.start(+len: U32, +i: U32, +phase: Nat, within: N.le(U32.to_nat(i), U32.to_nat(len)), small: N.le(phase, 16n)) ->
    N.le(cost(remaining(len, i), phase), Nat.add(Nat.mul(6n, U32.to_nat((len - i : U32))), 16n)):
  %Equal.sym(Nat, U32.to_nat((len - i : U32)), remaining(len, i), L.u32_sub_nat(len, i, within)) :
    N.le(cost(remaining(len, i), phase), Nat.add(Nat.mul(6n, _), 16n))
  start(remaining(len, i), phase, small)
