import Base
import ./archive-bounds-proof.bend as B
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def divided(+n: U32, +k: Nat, e: {L.pow2(9n) == 1n+k : Nat}) -> {U32.to_nat(U32.shrn(n, 9n)) == Nat.div(U32.to_nat(n), 1n+k) : Nat}:
  %e : {U32.to_nat(U32.shrn(n, 9n)) == Nat.div(U32.to_nat(n), _) : Nat}
  Field.shrn_nat(n, 9n)

def blocks(+n: U32, +q: Nat, +k: Nat, pow: {L.pow2(9n) == 1n+k : Nat}, e: {U32.to_nat(n) == Nat.mul(q, 1n+k) : Nat}) ->
    {U32.to_nat(U32.shrn(n, 9n)) == q : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.shrn(n, 9n)), Nat.div(U32.to_nat(n), 1n+k), divided(n, k, pow)) : {_ == q : Nat}
  %Equal.sym(Nat, U32.to_nat(n), Nat.mul(q, 1n+k), e) : {Nat.div(_, 1n+k) == q : Nat}
  N.mul_div_cancel(q, k)

def enough(+n: U32, +q: Nat, +count: Nat, +end: U32, +eq: {U32.to_nat(U32.shrn(n, 9n)) == q : Nat},
    room: N.le(Nat.add(q, 2n), U32.to_nat(end)), used: N.le(count, q)) ->
    {U32.to_nat(U32.add(U32.shrn(n, 9n), 2)) == Nat.add(count, 2n+Nat.sub(q, count)) : Nat}:
  +v = U32.shrn(n, 9n)
  +r = Nat.sub(q, count)
  +x = U32.to_nat(v)
  +need : N.le(Nat.add(x, 2n), U32.to_nat(end)) =
    (%Equal.sym(Nat, x, q, eq) : N.le(Nat.add(_, 2n), U32.to_nat(end)); room)
  %Equal.sym(Nat, U32.to_nat(U32.add(v, 2)), Nat.add(x, 2n), B.exact(v, 2, end, need)) : {_ == Nat.add(count, 2n+r) : Nat}
  %Equal.sym(Nat, x, q, eq) : {Nat.add(_, 2n) == Nat.add(count, 2n+r) : Nat}
  %N.add_sub_of_le(count, q, used) : {Nat.add(_, 2n) == Nat.add(count, 2n+r) : Nat}
  %N.add_zero(r) : {Nat.add(Nat.add(count, r), 2n) == Nat.add(count, 2n+_) : Nat}
  %N.add_succ(r, 0n) : {Nat.add(Nat.add(count, r), 2n) == Nat.add(count, 1n+_) : Nat}
  %N.add_succ(r, 1n) : {Nat.add(Nat.add(count, r), 2n) == Nat.add(count, _) : Nat}
  N.add_assoc(count, r, 2n)
