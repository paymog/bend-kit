import Base
import ./tar.bend as Tar
import ./header-sum-proof.bend as HS
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def reflex(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, a), Nat.is_eq(U32.to_nat(a), U32.to_nat(a)), L.u32_is_eq_nat(a, a)) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(a))

def check(+before: U32, +after: U32, +left: U32, +right: U32,
    e: {U32.add(U32.sub(U32.sub(after, left), right), 256) == before : U32}) ->
    {U32.is_eq(before, U32.add(U32.sub(U32.sub(after, left), right), 256)) == True{} : Bool}:
  %Equal.sym(U32, U32.add(U32.sub(U32.sub(after, left), right), 256), before, e) : {U32.is_eq(before, _) == True{} : Bool}
  reflex(before)

def accepts(+t: Tree.Tree<U32>, +r: Tree.Tree<U32>, +before: U32, +after: U32, +src: Nat, +dst: Nat,
    old: HS.HeaderSum(t, before, src), new: HS.HeaderSum(r, after, dst),
    left: {Tree.read(U32, t, 37) == 538976288 : U32}, right: {Tree.read(U32, t, 38) == 538976288 : U32}, outside: {src == dst : Nat}) ->
    {U32.is_eq(before, U32.add(U32.sub(U32.sub(after, Tar.wsum(Tree.read(U32, r, 37))), Tar.wsum(Tree.read(U32, r, 38))), 256)) == True{} : Bool}:
  check(before, after, Tar.wsum(Tree.read(U32, r, 37)), Tar.wsum(Tree.read(U32, r, 38)),
    HS.checksum.revised(t, r, before, after, src, dst, old, new, left, right, outside))
