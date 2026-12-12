import Base
import ../bits/field-proof.bend as Field
import bend-mathlib@0.8.0.0/nat.bend as N

def next_mul(+x: Nat, +block: Nat) -> {Nat.mul(1n+x, block) == Nat.add(Nat.mul(x, block), block) : Nat}:
  %N.add_zero(x) : {Nat.mul(1n+_, block) == Nat.add(Nat.mul(x, block), block) : Nat}
  %N.add_succ(x, 0n) : {Nat.mul(_, block) == Nat.add(Nat.mul(x, block), block) : Nat}
  %N.one_mul(block) : {Nat.mul(Nat.add(x, 1n), block) == Nat.add(Nat.mul(x, block), _) : Nat}
  N.add_mul(x, 1n, block)

def aligned_room(+blocks: Nat, +next: Nat, +block: Nat, +extra: Nat, +x: Nat, +limit: Nat,
    +h: {x == Nat.mul(blocks, block) : Nat}, +e: {limit == Nat.mul(next, block) : Nat},
    +small: N.lt(extra, block), +inside: N.lt(x, limit)) -> N.lt(Nat.add(x, extra), limit):
  +a = Nat.mul(blocks, block)
  +b = Nat.mul(next, block)
  +q : N.lt(blocks, next) = N.lt_of_mul_lt_mul_right(blocks, next, block,
    (%h : N.lt(_, b); %e : N.lt(x, _); inside))
  +grow : N.le(Nat.add(a, block), b) =
    (%next_mul(blocks, block) : N.le(_, b);
     N.mul_le_mul_right(1n+blocks, next, block, N.succ_le_of_lt(blocks, next, q)))
  %Equal.sym(Nat, x, a, h) : N.lt(Nat.add(_, extra), limit)
  %Equal.sym(Nat, limit, b, e) : N.lt(Nat.add(a, extra), _)
  N.lt_of_lt_of_le(Nat.add(a, extra), Nat.add(a, block), b, N.add_lt_add_left(extra, block, a, small), grow)

def word_alignment(+p: U32, +q: Nat, +es: {U32.to_nat(p) == Nat.mul(q, 4n) : Nat}) ->
    {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat}:
  +x = U32.to_nat(p)
  +k = U32.to_nat(U32.shrn(p, 2n))
  +div = Nat.div(x, 4n)
  +e : {k == q : Nat} = Equal.trans(Nat, k, div, q, Field.shrn_nat(p, 2n),
    (%Equal.sym(Nat, x, Nat.mul(q, 4n), es) : {Nat.div(_, 4n) == q : Nat}; N.mul_div_cancel(q, 3n)))
  %Equal.sym(Nat, k, q, e) : {x == Nat.mul(_, 4n) : Nat}
  es
