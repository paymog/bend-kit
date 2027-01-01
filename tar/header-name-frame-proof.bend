import Base
import ./checksum-patch-proof.bend as Patch
import ./header-edge-proof.bend as Edge
import ./header-proof.bend as H
import ./header-write-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def preserve(+left: Bool, +f: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +lim: Nat,
    +mode: U32, +size: U32, +kind: U32, +hd: N.lt(d, 32n), +hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), +hu: N.le(lim, L.pow2(32n)),
    +sep: {Edge.separated(left, H.span.len(xs), i) == True{} : Bool}, +end: N.lt(265n, lim),
    +inside: N.lt(Nat.add(H.span.len(xs), U32.to_nat(i)), lim), old: Edge.Keeps(d, t, xs, i)) -> Edge.Keeps(d, Patch.patched(f, W.fields(t, mode, size, kind)), xs, i):
  +h = W.fields(t, mode, size, kind)
  Edge.patch(left, f, xs, h, d, lim, i, hd, hl, hu, sep, end, inside,
    Edge.fields(left, xs, t, d, lim, i, mode, size, kind, hd, hl, hu, sep, end, inside, old))

def byte_zero(+d: Nat, +t: Tree.Tree<U32>, +i: U32, keep: Edge.Keeps(d, t, 0 <> Nil{}, i)) -> {Packed.peek(t, i) == 0 : U32}:
  (_, (h, _)) = keep
  h

def kept_zero(+left: Bool, +f: Nat, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +lim: Nat,
    +mode: U32, +size: U32, +kind: U32, +hd: N.lt(d, 32n), +hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), +hu: N.le(lim, L.pow2(32n)),
    +sep: {Edge.separated(left, 1n, i) == True{} : Bool}, +end: N.lt(265n, lim), +inside: N.lt(1n+U32.to_nat(i), lim),
    sh: Shape.shape(d, Packed.as_bits(t)), old: {Packed.peek(t, i) == 0 : U32}) ->
    {Packed.peek(Patch.patched(f, W.fields(t, mode, size, kind)), i) == 0 : U32}:
  byte_zero(d, Patch.patched(f, W.fields(t, mode, size, kind)), i, preserve(left, f, 0 <> Nil{}, t, i, d, lim, mode, size, kind, hd, hl, hu, sep, end, inside, (sh, (old, Unit{}))))
