import Base
import ../bytes/bytes.bend as Bytes
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
import ../bytes/reverse-proof.bend as R
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def zeros_after(+n: Nat, +s: String, +h: N.le(String.length(s), n)) -> Lane.Zero(Lane.drop_s(n, s)):
  Ops.zero_rw(Lane.drop_s(n, s), SNil{}, Lane.drop_past(n, s, h), Unit{})

def shape_at(+len: U32, +t: Tree.Tree<U32>, +d: Nat, h: {d == Bytes.depth(Bytes.words(len)) : Nat}, sh: Shape.shape(d, Packed.as_bits(t))) ->
    Shape.shape(Bytes.depth(Bytes.words(len)), Packed.as_bits(t)):
  %h : Shape.shape(_, Packed.as_bits(t))
  sh

def canonical_full(+len: U32, +t: Tree.Tree<U32>, +d: Nat, +lim: Nat, h: {Nat.mul(L.pow2(d), 4n) == U32.to_nat(len) : Nat},
    depth: {d == Bytes.depth(Bytes.words(len)) : Nat}, sh: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)),
    room: N.lt(Nat.add(U32.to_nat(len), 3n), lim), hu: N.le(lim, L.pow2(32n))) ->
    {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}:
  (a, b) = sh
  +tn = U32.to_nat(len)
  +s = M.bytes_of(t)
  +cap = Nat.mul(L.pow2(d), 4n)
  +size : {String.length(s) == tn : Nat} = Equal.trans(Nat, String.length(s), cap, tn, M.len_bytes(d, t, a), h)
  bound : N.le(String.length(s), tn) = (%size : N.le(String.length(s), _); N.le_refl(String.length(s)))
  R.canonical_tree(len, t, lim, room, hu, shape_at(len, t, d, depth, b), zeros_after(tn, s, bound))
