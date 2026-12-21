import Base
import ./archive-copy-proof.bend as Archive
import ./archive-grow-proof.bend as G
import ./frame-write-proof.bend as F
import ./header-archive-read-proof.bend as Read
import ./header-name-frame-proof.bend as Edge
import ./header-edge-proof.bend as BoundsEdge
import ./header-name-layout-proof.bend as Layout
import ./header-name-write-proof.bend as Write
import ./header-proof.bend as H
import ./name-accepted-proof.bend as Name
import ./pax-record-layout-proof.bend as Canon
import ./read-span-relocate-proof.bend as Span
import ./read-span-window-proof.bend as Text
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
  forget(n, t, mode, size, kind, Edge.preserve(True{}, F.header_words(size), xs, a, 0, 7n, limit, mode, size, kind, {==}, hl, hu, left, fixed, end,
    (Write.shape(n, t), Span.relocate(xs, t, a, 0, 0, Span.observed(k, t, 0),
       (%Equal.sym(Nat, H.span.len(xs), k, count) : Rel.BytesAt(_, t, a, 0, 0); before)))))


def zero_field(+left: Bool, +n: U32, +t: Tree.Tree<U32>, +i: U32, +mode: U32, +size: U32, +kind: U32,
    +limit: Nat, +hu: N.le(limit, L.pow2(32n)), +hl: N.le(limit, Nat.mul(L.pow2(7n), 4n)),
    +fixed: N.lt(265n, limit), +inside: N.lt(1n+U32.to_nat(i), limit),
    +sep: {BoundsEdge.separated(left, 1n, i) == True{} : Bool},
    +layout: Layout.Copied(n, t, Packed.alloc(512)),
    len: {String.length(M.take_s(U32.to_nat(n), M.bytes_of(t))) == U32.to_nat(n) : Nat},
    placed: N.le(U32.to_nat(n), U32.to_nat(i))) ->
    {Packed.peek(F.header_model(n, t, mode, size, kind), i) == 0 : U32}:
  +a = F.named(n, t)
  +j = U32.to_nat(i)
  Edge.kept_zero(left, F.header_words(size), a, i, 7n, limit, mode, size, kind, {==}, hl, hu, sep, fixed, inside, Write.shape(n, t),
    Layout.zero_at(n, t, i, layout, len, placed,
      N.lt_of_lt_of_le(j, limit, Nat.mul(L.pow2(7n), 4n), N.lt_trans(j, 1n+j, limit, N.lt_succ_self(j), inside), hl)))

def name_content(+n: U32, +s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +limit: Nat,
    +cs: {G.Canon(n, s) == True{} : Bool}, +ch: {G.Canon(512, h) == True{} : Bool},
    +rs: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +rh: N.lt(Nat.add(U32.to_nat(512), 3n), limit),
    +hu: N.le(limit, L.pow2(32n)), width: N.le(U32.to_nat(n), 512n),
    read: H.ReadSpan(Name.observations(U32.to_nat(n), s, 0), h, 0)) ->
    {W.window(0n, U32.to_nat(n), Archive.content(512, h)) == Archive.content(n, s) : String}:
  +k = U32.to_nat(n)
  +xs = Name.observations(k, s, 0)
  +x = H.span.len(xs)
  +count = Name.observation_count(k, s, 0)
  +source = Archive.content(n, s)
  +head = Archive.content(512, h)
  +text = Text.text(xs)
  +a = W.window(0n, x, source)
  +b = W.window(0n, x, head)
  +fit_a : N.le(Nat.add(0n, x), k) = (%Equal.sym(Nat, x, k, count) : N.le(Nat.add(0n, _), k); N.le_refl(k))
  +fit_b : N.le(Nat.add(0n, x), 512n) = (%Equal.sym(Nat, x, k, count) : N.le(Nat.add(0n, _), 512n); width)
  %count : {W.window(0n, _, head) == source : String}
  Equal.trans(String, b, text, source, Text.content(xs, 512, h, 0, limit, ch, rh, hu, fit_b, read),
    Equal.trans(String, text, a, source,
      Equal.sym(String, a, text, Text.content(xs, n, s, 0, limit, cs, rs, hu, fit_a, Span.observed(k, s, 0))),
      (%Equal.sym(Nat, x, k, count) : {W.window(0n, _, source) == source : String}; Read.whole(n, s, limit, cs, rs, hu))))
