import Base
import ./tar.bend as Tar
import ./checksum-accept-proof.bend as Check
import ./checksum-proof.bend as Sum
import ./header-proof.bend as H
import ./header-sum-proof.bend as HS
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def patched(+f: Nat, +t: Tree.Tree<U32>) -> Tree.Tree<U32>:
  Sum.checksum.tree(t, H.sum(f, t, 0, 0))

def agrees(+f: Nat, +t: Tree.Tree<U32>) -> Data:
  +r = patched(f, t)
  +s = H.sum(f, r, 0, 0)
  {U32.is_eq(H.sum(f, t, 0, 0), U32.add(U32.sub(U32.sub(s, Tar.wsum(Tree.read(U32, r, 37))), Tar.wsum(Tree.read(U32, r, 38))), 256)) == True{} : Bool}

def accept(+f: Nat, +cap: Nat, +t: Tree.Tree<U32>, +ef: {f == 128n : Nat}, +ec: {cap == L.pow2(18n) : Nat},
    left: {Tree.read(U32, t, 37) == 538976288 : U32}, right: {Tree.read(U32, t, 38) == 538976288 : U32},
    outside: {Sum.outside.sum(t) == Sum.outside.sum(patched(f, t)) : Nat}) -> agrees(f, t):
  +r = patched(f, t)
  +ck = H.sum(f, t, 0, 0)
  +s = H.sum(f, r, 0, 0)
  +a = Sum.outside.sum(t)
  +b = Sum.outside.sum(r)
  old : HS.HeaderSum(t, ck, a) = HS.exact.header(f, cap, t, ef, ec)
  fresh : HS.HeaderSum(r, s, b) = HS.exact.header(f, cap, r, ef, ec)
  Check.accepts(t, r, ck, s, a, b, old, fresh, left, right, outside)

def nz(+f: Nat, +cap: Nat, +t: Tree.Tree<U32>, ef: {f == 128n : Nat}, +ec: {cap == L.pow2(18n) : Nat},
    trailer: {U32.and(U32.shrn(Tree.read(U32, patched(f, t), 38), 24n), 255) == 32 : U32}) -> {U32.is_eq(H.sum(f, patched(f, t), 0, 0), 0) == False{} : Bool}:
  +r = patched(f, t)
  +s = H.sum(f, r, 0, 0)
  HS.header.positive(r, s, Sum.outside.sum(r), cap, ec, HS.exact.header(f, cap, r, ef, ec), trailer)
