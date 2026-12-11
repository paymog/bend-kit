import Base
import ./tar.bend as Tar
import ./checksum-outside-proof.bend as Outside
import ./checksum-patch-proof.bend as Patch
import ./checksum-proof.bend as C
import ./header-checked-read-proof.bend as Read
import ./header-proof.bend as H
import ./header-roundtrip-proof.bend as R
import ./header-write-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def sum.read(+f: Nat, +t: Tree.Tree<U32>, eq: {f == 128n : Nat}) ->
    {Tar.bsum(Tree.reify(U32, t), 0) == (Tree.reify(U32, t), H.sum(f, t, 0, 0)) : Array<U32> & U32}:
  %Equal.sym(Nat, f, 128n, eq) : {Tar.bsum(Tree.reify(U32, t), 0) == (Tree.reify(U32, t), H.sum(_, t, 0, 0)) : Array<U32> & U32}
  W.block.sum(t)

def agree.read(+r: Tree.Tree<U32>, +ck: U32, +s: U32,
    h: {U32.is_eq(ck, U32.add(U32.sub(U32.sub(s, Tar.wsum(Tree.read(U32, r, 37))), Tar.wsum(Tree.read(U32, r, 38))), 256)) == True{} : Bool}) ->
    {U32.is_eq(ck, R.Revised(s, r, 0)) == True{} : Bool}:
  h

def read(+f: Nat, +cap: Nat, +t: Tree.Tree<U32>, +size: U32, +kind: U32, +ef: {f == 128n : Nat}, +ec: {cap == L.pow2(18n) : Nat},
    left: {Tree.read(U32, t, 37) == 538976288 : U32}, right: {Tree.read(U32, t, 38) == 538976288 : U32},
    frame: {C.outside.sum(t) == C.outside.sum(Patch.patched(f, t)) : Nat},
    trailer: {Packed.peek(Patch.patched(f, t), 155) == 32 : U32},
    ck: {Tar.oct(Tree.reify(U32, Patch.patched(f, t)), 148, 8) == (Tree.reify(U32, Patch.patched(f, t)), H.sum(f, t, 0, 0), True{}) : Array<U32> & U32 & Bool},
    sz: {Tar.oct(Tree.reify(U32, Patch.patched(f, t)), 124, 12) == (Tree.reify(U32, Patch.patched(f, t)), size, True{}) : Array<U32> & U32 & Bool},
    ty: {Packed.peek(Patch.patched(f, t), 156) == kind : U32}) ->
    R.HeaderRead(512, Patch.patched(f, t), H.sum(f, Patch.patched(f, t), 0, 0), size, kind,
      Tar.hdr.read(Bytes.Bytes{512, Tree.reify(U32, Patch.patched(f, t))}, 0)):
  +r = Patch.patched(f, t)
  +s = H.sum(f, r, 0, 0)
  Read.read(512, r, 0, H.sum(f, t, 0, 0), s, size, kind, agree.read(r, H.sum(f, t, 0, 0), s, Patch.accept(f, cap, t, ef, ec, left, right, frame)),
    Patch.nz(f, cap, t, ef, ec, trailer), sum.read(f, r, ef), ck, sz, ty)

def more_shapes(+d: Nat, +t: Tree.Tree<U32>, pair: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t))) ->
    Shape.shape(d, Packed.as_bits(t)) & (Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t))):
  (a, b) = pair
  (a, Shape.shape_copy(d, Packed.as_bits(t), b))

def five_shapes(+d: Nat, +t: Tree.Tree<U32>, shapes: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t))) ->
    Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)):
  (a, b, c) = shapes
  (a, b, more_shapes(d, t, Shape.shape_copy(d, Packed.as_bits(t), c)))
def finish_shapes(+f: Nat, +cap: Nat, +d: Nat, +lim: Nat, +words: Nat, +t: Tree.Tree<U32>, +size: U32, +kind: U32,
    +ef: {f == 128n : Nat}, +ec: {cap == L.pow2(18n) : Nat},
    +hd: N.lt(d, 32n), +hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), +hu: N.le(lim, L.pow2(32n)), +end: N.lt(265n, lim),
    wl: N.le(words, L.pow2(d)), wu: N.lt(words, L.pow2(32n)), h38: N.lt(38n, L.pow2(d)), left_in: N.le(37n, words), right_in: N.le(128n, words),
    shapes: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)),
    left: {Tree.read(U32, t, 37) == 538976288 : U32}, right: {Tree.read(U32, t, 38) == 538976288 : U32}, +trailer: {Packed.peek(t, 155) == 32 : U32},
    size_bytes: H.ReadSpan(H.digits(11n, size, 0 <> Nil{}), t, 124), ty: {Packed.peek(t, 156) == kind : U32}) ->
    R.HeaderRead(512, Patch.patched(f, t), H.sum(f, Patch.patched(f, t), 0, 0), size, kind,
      Tar.hdr.read(Bytes.Bytes{512, Tree.reify(U32, Patch.patched(f, t))}, 0)):
  (a, b, c, e, g) = shapes
  +v = H.sum(f, t, 0, 0)
  +r = Patch.patched(f, t)
  +end_ck = W.under(156n, lim, {==}, end)
  +end_ty = W.under(157n, lim, {==}, end)
  frame : {C.outside.sum(t) == C.outside.sum(r) : Nat} =
    Outside.total(37n, 89n, d, words, t, v, Shape.shape_copy(d, Packed.as_bits(t), a), hd, wl, wu, h38, {==}, {==}, left_in, right_in)
  tr : {Packed.peek(r, 155) == 32 : U32} = W.patch.trailer(d, lim, t, v, Shape.shape_copy(d, Packed.as_bits(t), b), hd, hl, hu, end_ck, trailer)
  ck : {Tar.oct(Tree.reify(U32, r), 148, 8) == (Tree.reify(U32, r), v, True{}) : Array<U32> & U32 & Bool} =
    C.field.read(r, 148, v, C.header.small(f, cap, t, ef, ec), C.checksum.write(d, lim, t, v, Shape.shape_copy(d, Packed.as_bits(t), c), hd, hl, hu, end_ck, trailer))
  sz : {Tar.oct(Tree.reify(U32, r), 124, 12) == (Tree.reify(U32, r), size, True{}) : Array<U32> & U32 & Bool} =
    W.patch.size(d, lim, t, size, v, e, hd, hl, hu, end, size_bytes)
  kt : {Packed.peek(r, 156) == kind : U32} =
    W.span.byte(r, 156, kind, W.patch.kind(d, lim, t, kind, v, Shape.shape_copy(d, Packed.as_bits(t), g), hd, hl, hu, end_ty, ty))
  read(f, cap, t, size, kind, ef, ec, left, right, frame, tr, ck, sz, kt)

def finish(+f: Nat, +cap: Nat, +d: Nat, +lim: Nat, +words: Nat, +t: Tree.Tree<U32>, +size: U32, +kind: U32,
    +ef: {f == 128n : Nat}, +ec: {cap == L.pow2(18n) : Nat},
    +hd: N.lt(d, 32n), +hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), +hu: N.le(lim, L.pow2(32n)), +end: N.lt(265n, lim),
    wl: N.le(words, L.pow2(d)), wu: N.lt(words, L.pow2(32n)), h38: N.lt(38n, L.pow2(d)), left_in: N.le(37n, words), right_in: N.le(128n, words),
    shape: Shape.shape(d, Packed.as_bits(t)), spans: H.ReadSpan(W.space.bytes(), t, 148) & H.ReadSpan(W.space.bytes(), t, 152),
    size_bytes: H.ReadSpan(H.digits(11n, size, 0 <> Nil{}), t, 124), ty: {Packed.peek(t, 156) == kind : U32}) ->
    R.HeaderRead(512, Patch.patched(f, t), H.sum(f, Patch.patched(f, t), 0, 0), size, kind,
      Tar.hdr.read(Bytes.Bytes{512, Tree.reify(U32, Patch.patched(f, t))}, 0)):
  (pre, (a, b, c, +d0, rest)) = spans
  finish_shapes(f, cap, d, lim, words, t, size, kind, ef, ec, hd, hl, hu, end, wl, wu, h38, left_in, right_in,
    five_shapes(d, t, more_shapes(d, t, Shape.shape_copy(d, Packed.as_bits(t), shape))),
    C.spaces.left(t, pre), C.spaces.right(t, (a, b, c, d0, Unit{})), d0, size_bytes, ty)

def from_fields(+f: Nat, +cap: Nat, +d: Nat, +lim: Nat, +words: Nat, +t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32,
    ef: {f == 128n : Nat}, ec: {cap == L.pow2(18n) : Nat},
    +hd: N.lt(d, 32n), +hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), +hu: N.le(lim, L.pow2(32n)), +end: N.lt(265n, lim),
    wl: N.le(words, L.pow2(d)), wu: N.lt(words, L.pow2(32n)), h38: N.lt(38n, L.pow2(d)), left_in: N.le(37n, words), right_in: N.le(128n, words),
    shapes: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)),
    zero: {Packed.peek(t, 135) == 0 : U32}, byte: {Bytes.b8(kind) == kind : U32}) ->
    R.HeaderRead(512, Patch.patched(f, W.fields(t, mode, size, kind)), H.sum(f, Patch.patched(f, W.fields(t, mode, size, kind)), 0, 0), size, kind,
      Tar.hdr.read(Bytes.Bytes{512, Tree.reify(U32, Patch.patched(f, W.fields(t, mode, size, kind)))}, 0)):
  (a, b, c, e, g) = shapes
  +w = W.fields(t, mode, size, kind)
  nul = W.span.byte(W.ids(t, mode), 135, 0, W.ids.nul(d, lim, t, mode, Shape.shape_copy(d, Packed.as_bits(t), a), hd, hl, hu, W.under(136n, lim, {==}, end), (zero, Unit{})))
  finish(f, cap, d, lim, words, w, size, kind, ef, ec, hd, hl, hu, end, wl, wu, h38, left_in, right_in,
    W.fields.shape(d, t, mode, size, kind, b),
    W.spaces.split(w, W.fields.checksum(d, lim, t, mode, size, kind, c, hd, hl, hu, end)),
    W.fields.size(d, lim, t, mode, size, kind, e, hd, hl, hu, end, nul),
    W.fields.kind(d, lim, t, mode, size, kind, g, hd, hl, hu, end, byte))
