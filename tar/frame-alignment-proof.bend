import Base
import ./archive-fuel-proof.bend as Fuel
import ./tar.bend as Tar
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def quotient(+g: U32, +p: U32, +d: U32, +q: Nat, +b: Nat, +k: Nat,
    +head: {U32.to_nat(p) == Nat.mul(1n+q, b) : Nat},
    +total: {U32.to_nat(g) == Nat.add(U32.to_nat(p), U32.to_nat(Tar.pad(d))) : Nat},
    body: {U32.to_nat(Tar.pad(d)) == Nat.mul(k, b) : Nat}) -> {U32.to_nat(g) == Nat.mul(Nat.add(1n+q, k), b) : Nat}:
  %Equal.sym(Nat, Nat.mul(Nat.add(1n+q, k), b), Nat.add(Nat.mul(1n+q, b), Nat.mul(k, b)), N.add_mul(1n+q, k, b)) : {U32.to_nat(g) == _ : Nat}
  %head : {U32.to_nat(g) == Nat.add(_, Nat.mul(k, b)) : Nat}
  %body : {U32.to_nat(g) == Nat.add(U32.to_nat(p), _) : Nat}
  total

def advance_room(+o: U32, +g: U32, +p: U32, +d: U32, +q: Nat, +k: Nat,
    +scale: {L.pow2(9n) == 1n+k : Nat}, +before: {U32.to_nat(o) == Nat.mul(q, 1n+k) : Nat},
    +head: {U32.to_nat(p) == Nat.mul(1n+q, 1n+k) : Nat},
    +total: {U32.to_nat(g) == Nat.add(U32.to_nat(p), U32.to_nat(Tar.pad(d))) : Nat},
    +x: Nat, +e: {U32.to_nat(Tar.pad(d)) == Nat.mul(x, 1n+k) : Nat}) ->
    &after: Nat -> {U32.to_nat(g) == Nat.mul(after, 1n+k) : Nat} & N.le(1n+U32.to_nat(U32.shrn(o, 9n)), U32.to_nat(U32.shrn(g, 9n))):
  +a = Nat.add(1n+q, x)
  +g_eq = quotient(g, p, d, q, 1n+k, x, head, total, e)
  (a, g_eq,
   (%Equal.sym(Nat, U32.to_nat(U32.shrn(o, 9n)), q, Fuel.blocks(o, q, k, scale, before)) : N.le(1n+_, U32.to_nat(U32.shrn(g, 9n)));
    %Equal.sym(Nat, U32.to_nat(U32.shrn(g, 9n)), a, Fuel.blocks(g, a, k, scale, g_eq)) : N.le(1n+q, _);
    N.le_add_right(1n+q, x)))
