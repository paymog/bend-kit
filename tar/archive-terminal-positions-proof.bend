import Base
import ./archive-alignment-proof.bend as Align
import ./archive-end-geometry-proof.bend as G
import ./archive-fuel-proof.bend as Fuel
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word_index(+p: U32, +q: Nat, +block: Nat, +w: Nat,
    align: {U32.to_nat(p) == Nat.mul(q, block) : Nat}, scale: {block == Nat.mul(w, 4n) : Nat}) ->
    {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat}:
  +k = Nat.mul(q, w)
  Align.word_alignment(p, k, G.word_factor(q, block, w, U32.to_nat(p), align, scale))

def advance(+p: U32, +next: U32, +q: Nat, +block: Nat,
    +align: {U32.to_nat(p) == Nat.mul(q, block) : Nat}, +ends: {U32.to_nat(next) == Nat.add(U32.to_nat(p), block) : Nat}) ->
    {U32.to_nat(next) == Nat.mul(1n+q, block) : Nat}:
  +n = U32.to_nat(next)
  +m = Nat.mul(q, block)
  %Equal.sym(Nat, Nat.mul(1n+q, block), Nat.add(m, block), Align.next_mul(q, block)) : {n == _ : Nat}
  %align : {n == Nat.add(_, block) : Nat}
  ends

def count(+o: U32, +n: U32, +q: Nat, +k: Nat, +scale: {L.pow2(9n) == 1n+k : Nat},
    +old: {U32.to_nat(o) == Nat.mul(q, 1n+k) : Nat}, +next: {U32.to_nat(n) == Nat.mul(2n+q, 1n+k) : Nat}) ->
    N.le(Nat.add(U32.to_nat(U32.shrn(o, 9n)), 0n), U32.to_nat(U32.shrn(n, 9n))):
  +a = U32.to_nat(U32.shrn(o, 9n))
  +b = U32.to_nat(U32.shrn(n, 9n))
  %Equal.sym(Nat, a, q, Fuel.blocks(o, q, k, scale, old)) : N.le(Nat.add(_, 0n), b)
  %Equal.sym(Nat, b, 2n+q, Fuel.blocks(n, 2n+q, k, scale, next)) : N.le(Nat.add(q, 0n), _)
  %Equal.sym(Nat, Nat.add(q, 0n), q, N.add_zero(q)) : N.le(_, 2n+q)
  N.le_trans(q, 1n+q, 2n+q, N.le_of_lt(q, 1n+q, N.lt_succ_self(q)), N.le_of_lt(1n+q, 2n+q, N.lt_succ_self(1n+q)))
