import Base
import ./regex.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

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
