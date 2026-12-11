import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def add_at(+a: U32, +b: U32, +lim: Nat, bound: {L.pow2(32n) == lim : Nat}) ->
    {U32.to_nat(U32.add(a, b)) == Nat.mod(Nat.add(U32.to_nat(a), U32.to_nat(b)), lim) : Nat}:
  %bound : {U32.to_nat(U32.add(a, b)) == Nat.mod(Nat.add(U32.to_nat(a), U32.to_nat(b)), _) : Nat}
  L.u32_add_mod(a, b)

def add_assoc_at(+a: U32, +b: U32, +c: U32, +lim: Nat, +bound: {L.pow2(32n) == lim : Nat}) ->
    {U32.add(U32.add(a, b), c) == U32.add(a, U32.add(b, c)) : U32}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +z = U32.to_nat(c)
  +ab = U32.add(a, b)
  +bc = U32.add(b, c)
  L.u32_to_nat_inj(U32.add(ab, c), U32.add(a, bc),
    (%Equal.sym(Nat, U32.to_nat(U32.add(ab, c)), Nat.mod(Nat.add(U32.to_nat(ab), z), lim), add_at(ab, c, lim, bound)) : {_ == U32.to_nat(U32.add(a, bc)) : Nat}
     %Equal.sym(Nat, U32.to_nat(U32.add(a, bc)), Nat.mod(Nat.add(x, U32.to_nat(bc)), lim), add_at(a, bc, lim, bound)) : {Nat.mod(Nat.add(U32.to_nat(ab), z), lim) == _ : Nat}
     %Equal.sym(Nat, U32.to_nat(ab), Nat.mod(Nat.add(x, y), lim), add_at(a, b, lim, bound)) : {Nat.mod(Nat.add(_, z), lim) == Nat.mod(Nat.add(x, U32.to_nat(bc)), lim) : Nat}
     %Equal.sym(Nat, U32.to_nat(bc), Nat.mod(Nat.add(y, z), lim), add_at(b, c, lim, bound)) : {Nat.mod(Nat.add(Nat.mod(Nat.add(x, y), lim), z), lim) == Nat.mod(Nat.add(x, _), lim) : Nat}
     %Equal.sym(Nat, Nat.mod(Nat.add(Nat.mod(Nat.add(x, y), lim), z), lim), Nat.mod(Nat.add(Nat.add(x, y), z), lim), L.mod_add_left(Nat.add(x, y), z, lim)) : {_ == Nat.mod(Nat.add(x, Nat.mod(Nat.add(y, z), lim)), lim) : Nat}
     %Equal.sym(Nat, Nat.mod(Nat.add(x, Nat.mod(Nat.add(y, z), lim)), lim), Nat.mod(Nat.add(x, Nat.add(y, z)), lim), L.mod_add_right(x, Nat.add(y, z), lim)) : {Nat.mod(Nat.add(Nat.add(x, y), z), lim) == _ : Nat}
     Equal.cong(Nat, Nat, t => Nat.mod(t, lim), Nat.add(Nat.add(x, y), z), Nat.add(x, Nat.add(y, z)), N.add_assoc(x, y, z))))
