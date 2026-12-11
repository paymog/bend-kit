import Base
import ./archive-grow-proof.bend as G
import ./frame-write-proof.bend as F
import ./header-archive-read-proof.bend as Read
import ./header-name-frame-proof.bend as Edge
import ./header-name-layout-proof.bend as Layout
import ./header-name-write-proof.bend as Write
import ./header-proof.bend as H
import ./name-accepted-proof.bend as Name
import ./pax-record-layout-proof.bend as Canon
import ./read-span-relocate-proof.bend as Span
import ./window-proof.bend as W
import ./window-relocate-proof.bend as Window
import ./header-relocate-proof.bend as Rel
import ../bits/array-proof.bend as Shape
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Bytes
import ../bytes/canonical-model.bend as M
import ../bytes/lane-proof.bend as Lane
import ../bytes/reverse-proof.bend as Bounds
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def wire(+n: U32, +t: Tree.Tree<U32>, +copy: Layout.Copied(n, t, Packed.alloc(512)),
    len: {String.length(M.take_s(U32.to_nat(n), M.bytes_of(t))) == U32.to_nat(n) : Nat}) ->
    {W.window(0n, U32.to_nat(n), M.bytes_of(t)) == W.window(0n, U32.to_nat(n), M.bytes_of(F.named(n, t))) : String}:
  +k = U32.to_nat(n)
  +s = M.take_s(k, M.bytes_of(t))
  +z = Lane.drop_s(k, M.bytes_of(Packed.alloc(512)))
  %Equal.sym(String, M.bytes_of(F.named(n, t)), s ++ z, copy) : {s == W.window(0n, k, _) : String}
  %len : {s == W.window(0n, _, s ++ z) : String}
  Equal.sym(String, W.window(0n, String.length(s), s ++ z), s, M.take_append_len(s, z))

def copied(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, +c: {G.Canon(n, t) == True{} : Bool},
    +room: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +hu: N.le(lim, L.pow2(32n)), +width: N.le(U32.to_nat(n), 100n),
    +layout: Layout.Copied(n, t, Packed.alloc(512))) -> Rel.BytesAt(U32.to_nat(n), t, F.named(n, t), 0, 0):
  +d = Bytes.depth(Bytes.words(n))
  +hd = Bounds.depth_of(n, lim, room, hu)
  +k = U32.to_nat(n)
  Window.bytes_loop(k, k, 0n, d, 7n, t, F.named(n, t), 0, 0,
    Shape.shape_copy(d, Packed.as_bits(t), Canon.shape(n, t, c)), Shape.shape_copy(7n, Packed.as_bits(F.named(n, t)), Write.shape(n, t)),
    hd, {==}, Read.byte_cap(d, hd), Read.byte_cap(7n, {==}),
    (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.le(_, Nat.mul(L.pow2(d), 4n)); Bounds.cap_of(n, lim, room, hu)),
    (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.le(_, 512n); N.le_trans(k, 100n, 512n, width, {==})),
    N.le_refl(k), wire(n, t, layout, Layout.copied_size(n, n, t, lim, c, room, hu, N.le_refl(k))))
def forget(+n: U32, +t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32,
    kept: Shape.shape(7n, Packed.as_bits(F.header_model(n, t, mode, size, kind))) &
      H.ReadSpan(Name.observations(U32.to_nat(n), t, 0), F.header_model(n, t, mode, size, kind), 0)) ->
    H.ReadSpan(Name.observations(U32.to_nat(n), t, 0), F.header_model(n, t, mode, size, kind), 0):
  (_, h) = kept
  h


def name_field(+n: U32, +t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32,
    +limit: Nat, +hu: N.le(limit, L.pow2(32n)), +hl: N.le(limit, 512n), +fixed: N.lt(265n, limit),
    +width: N.le(U32.to_nat(n), 100n), before: Rel.BytesAt(U32.to_nat(n), t, F.named(n, t), 0, 0)) ->
    H.ReadSpan(Name.observations(U32.to_nat(n), t, 0), F.header_model(n, t, mode, size, kind), 0):
  +k = U32.to_nat(n)
  +xs = Name.observations(k, t, 0)
  +count = Name.observation_count(k, t, 0)
  +a = F.named(n, t)
  +left : N.le(Nat.add(H.span.len(xs), 0n), 100n) =
    (%Equal.sym(Nat, H.span.len(xs), k, count) : N.le(Nat.add(_, 0n), 100n); %Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.le(_, 100n); width)
  +end : N.lt(Nat.add(H.span.len(xs), 0n), limit) = N.lt_of_le_of_lt(Nat.add(H.span.len(xs), 0n), 265n, limit,
    N.le_trans(Nat.add(H.span.len(xs), 0n), 100n, 265n, left, {==}), fixed)
  forget(n, t, mode, size, kind, Edge.preserve(True{}, 128n, xs, a, 0, 7n, limit, mode, size, kind, {==}, hl, hu, left, fixed, end,
    (Write.shape(n, t), Span.relocate(xs, t, a, 0, 0, Span.observed(k, t, 0),
       (%Equal.sym(Nat, H.span.len(xs), k, count) : Rel.BytesAt(_, t, a, 0, 0); before)))))

