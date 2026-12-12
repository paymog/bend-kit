import Base
import ./checksum-patch-proof.bend as Patch
import ./frame-write-proof.bend as Frame
import ./header-canonical-proof.bend as Canon
import ./header-emitted-proof.bend as E
import ./header-frame-proof.bend as F
import ./header-name-write-proof.bend as Name
import ./header-proof.bend as H
import ./header-write-proof.bend as W
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def patched_shape(+f: Nat, +d: Nat, +t: Tree.Tree<U32>, sh: Shape.shape(d, Packed.as_bits(t))) -> Shape.shape(d, Packed.as_bits(Patch.patched(f, t))):
  +v = H.sum(f, t, 0, 0)
  F.oct.shape(6n, d, Packed.poke(t, 154, 0), 153, v, F.put.shape(d, t, 154, 0, sh))

def canon(+len: U32, +t: Tree.Tree<U32>, +d: Nat, +f: Nat, +lim: Nat, +mode: U32, +size: U32, +kind: U32,
    fit: N.lt(Nat.add(U32.to_nat(len), 3n), lim), hu: N.le(lim, L.pow2(32n)),
    cap: {Nat.mul(L.pow2(d), 4n) == U32.to_nat(len) : Nat}, depth: {d == Local.depth(Local.words(len)) : Nat},
    sh: Shape.shape(d, Packed.as_bits(t))) ->
    {Local.canonical(Local.Bytes{len, Tree.reify(U32, Patch.patched(f, W.fields(t, mode, size, kind)))}) == True{} : Bool}:
  +w = W.fields(t, mode, size, kind)
  +r = Patch.patched(f, w)
  Canon.canonical_full(len, r, d, lim, cap, depth, Shape.shape_copy(d, Packed.as_bits(r), patched_shape(f, d, w, W.fields.shape(d, t, mode, size, kind, sh))), fit, hu)

def words(+n: U32, +src: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32, +lim: Nat, +f: Nat, +cap: Nat, +w: Nat,
    ef: {f == 128n : Nat}, ec: {cap == L.pow2(18n) : Nat},
    hl: N.le(lim, Nat.mul(L.pow2(7n), 4n)), hu: N.le(lim, L.pow2(32n)), end: N.lt(265n, lim),
    wl: N.le(w, L.pow2(7n)), wu: N.lt(w, L.pow2(32n)), le37: N.le(37n, w), le128: N.le(128n, w),
    zero: {Packed.peek(Frame.named(n, src), 135) == 0 : U32}, byte: {Bytes.b8(kind) == kind : U32}) ->
    E.Evidence(f, Patch.patched(f, W.fields(Frame.named(n, src), mode, size, kind)), H.sum(f, W.fields(Frame.named(n, src), mode, size, kind), 0, 0), size, kind):
  +t = Frame.named(n, src)
  E.from_fields(f, cap, 7n, lim, w, t, mode, size, kind, ef, ec, {==}, hl, hu, end, wl, wu, {==}, le37, le128,
    E.five_shapes(7n, t, E.more_shapes(7n, t, Shape.shape_copy(7n, Packed.as_bits(t), Name.shape(n, src)))), zero, byte)
