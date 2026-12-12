import Base
import bend-mathlib@0.8.0.0/nat.bend as N

# A suffix index lies below the next block's start.
def end_before(+rank: Nat, +width: Nat, +suffix: Nat, h: N.lt(suffix, width)) ->
    N.lt(Nat.add(Nat.mul(rank, width), suffix), Nat.mul(1n+rank, width)):
  +base = Nat.mul(rank, width)
  %N.add_comm(base, width) : N.lt(Nat.add(base, suffix), _)
  N.add_lt_add_left(suffix, width, base, h)

def before(+i: Nat, +j: Nat, +width: Nat, +a: Nat, +b: Nat, hij: N.lt(i, j), ha: N.lt(a, width)) ->
    N.lt(Nat.add(Nat.mul(i, width), a), Nat.add(Nat.mul(j, width), b)):
  +edge = Nat.mul(1n+i, width)
  +base = Nat.mul(j, width)
  +x = Nat.add(Nat.mul(i, width), a)
  N.lt_of_lt_of_le(x, edge, Nat.add(base, b), end_before(i, width, a, ha),
    N.le_trans(edge, base, Nat.add(base, b), N.mul_le_mul_right(1n+i, j, width, N.succ_le_of_lt(i, j, hij)), N.le_add_right(base, b)))

def allocated(+rank: Nat, +count: Nat, +width: Nat, +suffix: Nat, live: N.lt(rank, count), inside: N.lt(suffix, width)) ->
    N.lt(Nat.add(Nat.mul(rank, width), suffix), Nat.mul(count, width)):
  N.lt_of_lt_of_le(Nat.add(Nat.mul(rank, width), suffix), Nat.mul(1n+rank, width), Nat.mul(count, width),
    end_before(rank, width, suffix, inside), N.mul_le_mul_right(1n+rank, count, width, N.succ_le_of_lt(rank, count, live)))
