import Base
import ./capture-capacity-proof.bend as Capacity
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Use the same bounds family as the abstract-index proof so checking the
# composition does not unfold the log2 rounds (bendlang/bend#1071).
def grow(+v: U32, +needed: Nat, +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fit: N.lt(U32.to_nat(v), lim),
    size: {U32.to_nat(v) == needed : Nat}, nz: {U32.is_ne(v, 0) == True{} : Bool}) ->
    Capacity.Bounds(U32.log2(v), needed):
  Capacity.sized(v, needed, lim, eq, fit, size, U32.log2(v), Capacity.floor(v, nz))
