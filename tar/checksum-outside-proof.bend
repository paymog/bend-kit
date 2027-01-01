import Base
import ./checksum-proof.bend as Sum
import ./checksum-frame-proof.bend as CK
import ../bits/array-proof.bend as Bound
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def segment(+f: Nat, +side: CK.Side, +d: Nat, +limit: Nat, +t: Tree.Tree<U32>, +v: U32, +k: U32, sh: Bound.shape(d, Packed.as_bits(t)),
    hd: N.lt(d, 32n), hcap: N.le(limit, L.pow2(d)), hu: N.lt(limit, L.pow2(32n)), h38: N.lt(38n, L.pow2(d)),
    outside: CK.Outside(side, k, f), end: N.le(Nat.add(f, U32.to_nat(k)), limit)) ->
    {Sum.plain.sum(f, t, k) == Sum.plain.sum(f, Sum.checksum.tree(t, v), k) : Nat}:
  Sum.plain.same(f, t, Sum.checksum.tree(t, v), k,
    CK.words.outside(f, side, d, limit, t, v, k, Bound.shape_copy(d, Packed.as_bits(t), sh), hd, hcap, hu, h38, outside, end))

def total(+f: Nat, +g: Nat, +d: Nat, +limit: Nat, +t: Tree.Tree<U32>, +v: U32,
    shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
    +hd: N.lt(d, 32n), +hcap: N.le(limit, L.pow2(d)), +hu: N.lt(limit, L.pow2(32n)), +h38: N.lt(38n, L.pow2(d)),
    left_of_checksum: CK.Outside(CK.Before{}, 0, f), right_of_checksum: CK.Outside(CK.After{}, 39, g),
    before: N.le(Nat.add(f, U32.to_nat(0)), limit), after: N.le(Nat.add(g, U32.to_nat(39)), limit)) ->
    {Sum.outside.range(f, g, t) == Sum.outside.range(f, g, Sum.checksum.tree(t, v)) : Nat}:
  (a, b) = shape
  +r = Sum.checksum.tree(t, v)
  left : {Sum.plain.sum(f, t, 0) == Sum.plain.sum(f, r, 0) : Nat} =
    segment(f, CK.Before{}, d, limit, t, v, 0, a, hd, hcap, hu, h38, left_of_checksum, before)
  right : {Sum.plain.sum(g, t, 39) == Sum.plain.sum(g, r, 39) : Nat} =
    segment(g, CK.After{}, d, limit, t, v, 39, b, hd, hcap, hu, h38, right_of_checksum, after)
  +l0 = Sum.plain.sum(f, t, 0)
  +l1 = Sum.plain.sum(f, r, 0)
  +r0 = Sum.plain.sum(g, t, 39)
  +r1 = Sum.plain.sum(g, r, 39)
  Equal.trans(Nat, Nat.add(l0, r0), Nat.add(l1, r0), Nat.add(l1, r1),
    Equal.cong(Nat, Nat, x => Nat.add(x, r0), l0, l1, left), Equal.cong(Nat, Nat, y => Nat.add(l1, y), r0, r1, right))
