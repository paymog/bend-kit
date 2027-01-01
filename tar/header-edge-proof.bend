import Base
import ./header-proof.bend as H
import ./header-frame-proof.bend as F
import ./header-write-proof.bend as W
import ./checksum-patch-proof.bend as Patch
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def separated(left: Bool, +n: Nat, +i: U32) -> Bool:
  match left:
    case True{}: Nat.is_le(Nat.add(n, U32.to_nat(i)), 100n)
    case False{}: Nat.is_le(265n, U32.to_nat(i))

def Keeps(+d: Nat, +t: Tree.Tree<U32>, +xs: List<&2, U32>, +i: U32) -> Type:
  Shape.shape(d, Packed.as_bits(t)) & H.ReadSpan(xs, t, i)

def oct_local(left: Bool, +f: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +lim: Nat, +i: U32, +j: U32, +v: U32,
    sh: Shape.shape(d, Packed.as_bits(t)), hd: N.lt(d, 32n), hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), hu: N.le(lim, L.pow2(32n)),
    sep: {separated(left, H.span.len(xs), i) == True{} : Bool}, lower: N.le(100n, U32.to_nat(j)), +upper: N.le(Nat.add(f, U32.to_nat(j)), 265n),
    end: N.lt(265n, lim), span_end: N.lt(Nat.add(H.span.len(xs), U32.to_nat(i)), lim), old: H.ReadSpan(xs, t, i)) ->
    H.ReadSpan(xs, H.oct(f, t, U32.sub(Packed.advance(f, j), 1), v), i):
  match left:
    case True{}:
      F.span.before.oct(f, xs, t, d, lim, i, j, v, Shape.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu,
        N.le_trans(Nat.add(H.span.len(xs), U32.to_nat(i)), 100n, U32.to_nat(j), sep, lower), W.under(Nat.add(f, U32.to_nat(j)), lim, upper, end), old)
    case False{}:
      F.span.after.oct(f, xs, t, d, lim, i, j, v, Shape.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu,
        N.le_trans(Nat.add(f, U32.to_nat(j)), 265n, U32.to_nat(i), upper, sep), span_end, old)

def oct_pair(+left: Bool, +f: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +lim: Nat, +i: U32, +j: U32, +v: U32,
    shapes: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)), hd: N.lt(d, 32n), hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), hu: N.le(lim, L.pow2(32n)),
    sep: {separated(left, H.span.len(xs), i) == True{} : Bool}, lower: N.le(100n, U32.to_nat(j)), upper: N.le(Nat.add(f, U32.to_nat(j)), 265n),
    end: N.lt(265n, lim), span_end: N.lt(Nat.add(H.span.len(xs), U32.to_nat(i)), lim), old: H.ReadSpan(xs, t, i)) ->
    Keeps(d, H.oct(f, t, U32.sub(Packed.advance(f, j), 1), v), xs, i):
  (a, b) = shapes
  (F.oct.shape(f, d, t, U32.sub(Packed.advance(f, j), 1), v, a), oct_local(left, f, xs, t, d, lim, i, j, v, b, hd, hl, hu, sep, lower, upper, end, span_end, old))

def oct(+left: Bool, +f: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +lim: Nat, +i: U32, +j: U32, +v: U32,
    hd: N.lt(d, 32n), hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), hu: N.le(lim, L.pow2(32n)),
    sep: {separated(left, H.span.len(xs), i) == True{} : Bool}, lower: N.le(100n, U32.to_nat(j)), upper: N.le(Nat.add(f, U32.to_nat(j)), 265n),
    end: N.lt(265n, lim), span_end: N.lt(Nat.add(H.span.len(xs), U32.to_nat(i)), lim), keep: Keeps(d, t, xs, i)) ->
    Keeps(d, H.oct(f, t, U32.sub(Packed.advance(f, j), 1), v), xs, i):
  (sh, old) = keep
  oct_pair(left, f, xs, t, d, lim, i, j, v, Shape.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu, sep, lower, upper, end, span_end, old)

def text_local(left: Bool, +s: String, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +lim: Nat, +i: U32, +j: U32,
    sh: Shape.shape(d, Packed.as_bits(t)), hd: N.lt(d, 32n), hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), hu: N.le(lim, L.pow2(32n)),
    sep: {separated(left, H.span.len(xs), i) == True{} : Bool}, lower: N.le(100n, U32.to_nat(j)), +upper: N.le(Nat.add(String.length(s), U32.to_nat(j)), 265n),
    end: N.lt(265n, lim), span_end: N.lt(Nat.add(H.span.len(xs), U32.to_nat(i)), lim), old: H.ReadSpan(xs, t, i)) -> H.ReadSpan(xs, H.text(s, t, j), i):
  match left:
    case True{}:
      F.span.before.text(xs, s, t, d, lim, i, j, Shape.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu,
        N.le_trans(Nat.add(H.span.len(xs), U32.to_nat(i)), 100n, U32.to_nat(j), sep, lower), W.under(Nat.add(String.length(s), U32.to_nat(j)), lim, upper, end), old)
    case False{}:
      F.span.after.text(xs, s, t, d, lim, i, j, Shape.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu,
        N.le_trans(Nat.add(String.length(s), U32.to_nat(j)), 265n, U32.to_nat(i), upper, sep), span_end, old)

def text_pair(+left: Bool, +s: String, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +lim: Nat, +i: U32, +j: U32,
    shapes: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)), hd: N.lt(d, 32n), hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), hu: N.le(lim, L.pow2(32n)),
    sep: {separated(left, H.span.len(xs), i) == True{} : Bool}, lower: N.le(100n, U32.to_nat(j)), upper: N.le(Nat.add(String.length(s), U32.to_nat(j)), 265n),
    end: N.lt(265n, lim), span_end: N.lt(Nat.add(H.span.len(xs), U32.to_nat(i)), lim), old: H.ReadSpan(xs, t, i)) -> Keeps(d, H.text(s, t, j), xs, i):
  (a, b) = shapes
  (F.text.shape(s, d, t, j, a), text_local(left, s, xs, t, d, lim, i, j, b, hd, hl, hu, sep, lower, upper, end, span_end, old))

def text(+left: Bool, +s: String, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +lim: Nat, +i: U32, +j: U32,
    hd: N.lt(d, 32n), hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), hu: N.le(lim, L.pow2(32n)),
    sep: {separated(left, H.span.len(xs), i) == True{} : Bool}, lower: N.le(100n, U32.to_nat(j)), upper: N.le(Nat.add(String.length(s), U32.to_nat(j)), 265n),
    end: N.lt(265n, lim), span_end: N.lt(Nat.add(H.span.len(xs), U32.to_nat(i)), lim), keep: Keeps(d, t, xs, i)) -> Keeps(d, H.text(s, t, j), xs, i):
  (sh, old) = keep
  text_pair(left, s, xs, t, d, lim, i, j, Shape.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu, sep, lower, upper, end, span_end, old)

def fields(+left: Bool, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +lim: Nat, +i: U32, +mode: U32, +size: U32, +kind: U32,
    +hd: N.lt(d, 32n), +hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), +hu: N.le(lim, L.pow2(32n)),
    +sep: {separated(left, H.span.len(xs), i) == True{} : Bool}, +end: N.lt(265n, lim), +span_end: N.lt(Nat.add(H.span.len(xs), U32.to_nat(i)), lim),
    keep: Keeps(d, t, xs, i)) -> Keeps(d, W.fields(t, mode, size, kind), xs, i):
  +m = H.oct(7n, t, 106, mode)
  +u = H.oct(7n, m, 114, 0)
  +g = W.ids(t, mode)
  +s = H.oct(11n, g, 134, size)
  +at = H.oct(11n, s, 146, 0)
  +sp = H.text("        ", at, 148)
  +kt = Packed.poke(sp, 156, kind)
  a = oct(left, 7n, xs, t, d, lim, i, 100, mode, hd, hl, hu, sep, {==}, {==}, end, span_end, keep)
  b = oct(left, 7n, xs, m, d, lim, i, 108, 0, hd, hl, hu, sep, {==}, {==}, end, span_end, a)
  c = oct(left, 7n, xs, u, d, lim, i, 116, 0, hd, hl, hu, sep, {==}, {==}, end, span_end, b)
  e = oct(left, 11n, xs, g, d, lim, i, 124, size, hd, hl, hu, sep, {==}, {==}, end, span_end, c)
  f = oct(left, 11n, xs, s, d, lim, i, 136, 0, hd, hl, hu, sep, {==}, {==}, end, span_end, e)
  q = text(left, "        ", xs, at, d, lim, i, 148, hd, hl, hu, sep, {==}, {==}, end, span_end, f)
  r = text(left, SCon{Chr{kind}, SNil{}}, xs, sp, d, lim, i, 156, hd, hl, hu, sep, {==}, {==}, end, span_end, q)
  text(left, "ustar\u{0}00", xs, kt, d, lim, i, 257, hd, hl, hu, sep, {==}, {==}, end, span_end, r)

def patch(+left: Bool, +f: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +lim: Nat, +i: U32,
    +hd: N.lt(d, 32n), +hl: N.le(lim, Nat.mul(L.pow2(d), 4n)), +hu: N.le(lim, L.pow2(32n)),
    +sep: {separated(left, H.span.len(xs), i) == True{} : Bool}, +end: N.lt(265n, lim), +span_end: N.lt(Nat.add(H.span.len(xs), U32.to_nat(i)), lim),
    keep: Keeps(d, t, xs, i)) -> Keeps(d, Patch.patched(f, t), xs, i):
  +z = Packed.poke(t, 154, 0)
  k = text(left, "\u{0}", xs, t, d, lim, i, 154, hd, hl, hu, sep, {==}, {==}, end, span_end, keep)
  oct(left, 6n, xs, z, d, lim, i, 148, H.sum(f, t, 0, 0), hd, hl, hu, sep, {==}, {==}, end, span_end, k)
