import Base
import ./tar.bend as Tar
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./header-proof.bend as H
import ./header-frame-proof.bend as F
import ./checksum-proof.bend as Sum
import ../bits/array-proof.bend as Bound
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def ids(+t: Tree.Tree<U32>, +mode: U32) -> Tree.Tree<U32>:
  H.oct(7n, H.oct(7n, H.oct(7n, t, 106, mode), 114, 0), 122, 0)

def ids.write(+t: Tree.Tree<U32>, +mode: U32) ->
  {Tar.oct.put(7n, Tar.oct.put(7n, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), 114, 0), 122, 0) == Tree.reify(U32, ids(t, mode)) : Array<U32>}:
  +m = H.oct(7n, t, 106, mode)
  +u = H.oct(7n, m, 114, 0)
  %Equal.sym(Array<U32>, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), Tree.reify(U32, m), H.write.oct(7n, t, 106, mode)) :
    {Tar.oct.put(7n, Tar.oct.put(7n, _, 114, 0), 122, 0) == Tree.reify(U32, ids(t, mode)) : Array<U32>}
  %Equal.sym(Array<U32>, Tar.oct.put(7n, Tree.reify(U32, m), 114, 0), Tree.reify(U32, u), H.write.oct(7n, m, 114, 0)) :
    {Tar.oct.put(7n, _, 122, 0) == Tree.reify(U32, ids(t, mode)) : Array<U32>}
  H.write.oct(7n, u, 122, 0)

def decorate(+t: Tree.Tree<U32>, +kind: U32) -> Tree.Tree<U32>:
  H.text("ustar\u{0}00", Packed.poke(H.text("        ", H.oct(11n, t, 146, 0), 148), 156, kind), 257)

def decorate.write(+t: Tree.Tree<U32>, +kind: U32) ->
  {Tar.put.str("ustar\u{0}00", Bytes.poke(Tar.put.str("        ", Tar.oct.put(11n, Tree.reify(U32, t), 146, 0), 148), 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}:
  +m = H.oct(11n, t, 146, 0)
  +s = H.text("        ", m, 148)
  +p = Packed.poke(s, 156, kind)
  %Equal.sym(Array<U32>, Tar.oct.put(11n, Tree.reify(U32, t), 146, 0), Tree.reify(U32, m), H.write.oct(11n, t, 146, 0)) :
    {Tar.put.str("ustar\u{0}00", Bytes.poke(Tar.put.str("        ", _, 148), 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}
  %Equal.sym(Array<U32>, Tar.put.str("        ", Tree.reify(U32, m), 148), Tree.reify(U32, s), H.write.text("        ", m, 148)) :
    {Tar.put.str("ustar\u{0}00", Bytes.poke(_, 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}
  %Hub.poke(s, 156, kind) : {Tar.put.str("ustar\u{0}00", _, 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}
  H.write.text("ustar\u{0}00", p, 257)

def fields(+t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32) -> Tree.Tree<U32>:
  decorate(H.oct(11n, ids(t, mode), 134, size), kind)

def fields.after.size(+t: Tree.Tree<U32>, +kind: U32, -a: Array<U32>, e: {a == Tree.reify(U32, t) : Array<U32>}) ->
  {Tar.put.str("ustar\u{0}00", Bytes.poke(Tar.put.str("        ", Tar.oct.put(11n, a, 146, 0), 148), 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}:
  %Equal.sym(Array<U32>, a, Tree.reify(U32, t), e) :
    {Tar.put.str("ustar\u{0}00", Bytes.poke(Tar.put.str("        ", Tar.oct.put(11n, _, 146, 0), 148), 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}
  decorate.write(t, kind)

def fields.write(+t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32) ->
  {Tar.hdr.fields(mode, size, kind, Tree.reify(U32, t)) == Tree.reify(U32, fields(t, mode, size, kind)) : Array<U32>}:
  +a = ids(t, mode)
  +b = H.oct(11n, a, 134, size)
  fields.after.size(b, kind, Tar.oct.put(11n, Tar.oct.put(7n, Tar.oct.put(7n, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), 114, 0), 122, 0), 134, size),
    Equal.trans(Array<U32>, Tar.oct.put(11n, Tar.oct.put(7n, Tar.oct.put(7n, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), 114, 0), 122, 0), 134, size),
      Tar.oct.put(11n, Tree.reify(U32, a), 134, size), Tree.reify(U32, b),
      Equal.cong(Array<U32>, Array<U32>, r => Tar.oct.put(11n, r, 134, size),
        Tar.oct.put(7n, Tar.oct.put(7n, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), 114, 0), 122, 0), Tree.reify(U32, a), ids.write(t, mode)),
      H.write.oct(11n, a, 134, size)))

def ids.shape(+d: Nat, +t: Tree.Tree<U32>, +mode: U32, h: Bound.shape(d, Packed.as_bits(t))) -> Bound.shape(d, Packed.as_bits(ids(t, mode))):
  +a = H.oct(7n, t, 106, mode)
  +b = H.oct(7n, a, 114, 0)
  F.oct.shape(7n, d, b, 122, 0, F.oct.shape(7n, d, a, 114, 0, F.oct.shape(7n, d, t, 106, mode, h)))

def decorate.shape(+d: Nat, +t: Tree.Tree<U32>, +kind: U32, h: Bound.shape(d, Packed.as_bits(t))) -> Bound.shape(d, Packed.as_bits(decorate(t, kind))):
  +m = H.oct(11n, t, 146, 0)
  +s = H.text("        ", m, 148)
  +p = Packed.poke(s, 156, kind)
  F.text.shape("ustar\u{0}00", d, p, 257, F.put.shape(d, s, 156, kind, F.text.shape("        ", d, m, 148, F.oct.shape(11n, d, t, 146, 0, h))))

def fields.shape(+d: Nat, +t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32, h: Bound.shape(d, Packed.as_bits(t))) -> Bound.shape(d, Packed.as_bits(fields(t, mode, size, kind))):
  +a = ids(t, mode)
  decorate.shape(d, H.oct(11n, a, 134, size), kind, F.oct.shape(11n, d, a, 134, size, ids.shape(d, t, mode, h)))

def under(+at: Nat, +lim: Nat, h: MNat.le(at, 265n), end: MNat.lt(265n, lim)) -> MNat.lt(at, lim):
  MNat.lt_of_le_of_lt(at, 265n, lim, h, end)

def span.poke.text(+xs: List<&2, U32>, +d: Nat, +lim: Nat, +s: Tree.Tree<U32>, +i: U32, +j: U32, +kind: U32, +k: U32, +text: String,
  shape: Bound.shape(d, Packed.as_bits(s)) & Bound.shape(d, Packed.as_bits(s)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(lim, Lemmas.pow2(32n)),
  left: MNat.le(Nat.add(H.span.len(xs), U32.to_nat(i)), U32.to_nat(j)), hp: MNat.lt(1n+U32.to_nat(j), lim),
  right: MNat.le(Nat.add(H.span.len(xs), U32.to_nat(i)), U32.to_nat(k)), ht: MNat.lt(Nat.add(String.length(text), U32.to_nat(k)), lim),
  old: H.ReadSpan(xs, s, i)) -> H.ReadSpan(xs, H.text(text, Packed.poke(s, j, kind), k), i):
  (sh1, sh2) = shape
  +p = Packed.poke(s, j, kind)
  ps = F.span.before.poke(xs, s, d, lim, i, j, kind, sh1, hd, hl, hu, left, hp, old)
  F.span.before.text(xs, text, p, d, lim, i, k, Bound.shape_copy(d, Packed.as_bits(p), F.put.shape(d, s, j, kind, sh2)),
    hd, hl, hu, right, ht, ps)

def decorate.spaces(+xs: List<&2, U32>, +d: Nat, +lim: Nat, +m: Tree.Tree<U32>, +i: U32, +kind: U32,
  shape: Bound.shape(d, Packed.as_bits(m)) & Bound.shape(d, Packed.as_bits(m)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  +hu: MNat.le(lim, Lemmas.pow2(32n)), +end: MNat.lt(265n, lim), +range: MNat.le(Nat.add(H.span.len(xs), U32.to_nat(i)), 136n),
  old: H.ReadSpan(xs, m, i)) -> H.ReadSpan(xs, H.text("ustar\u{0}00", Packed.poke(H.text("        ", m, 148), 156, kind), 257), i):
  (sh1, sh2) = shape
  +s = H.text("        ", m, 148)
  +pos = Nat.add(H.span.len(xs), U32.to_nat(i))
  ss = F.span.before.text(xs, "        ", m, d, lim, i, 148, Bound.shape_copy(d, Packed.as_bits(m), sh1),
    hd, hl, hu, MNat.le_trans(pos, 136n, 148n, range, {==}), under(156n, lim, {==}, end), old)
  span.poke.text(xs, d, lim, s, i, 156, kind, 257, "ustar\u{0}00", Bound.shape_copy(d, Packed.as_bits(s), F.text.shape("        ", d, m, 148, sh2)),
    hd, hl, hu, MNat.le_trans(pos, 136n, 156n, range, {==}), under(157n, lim, {==}, end),
    MNat.le_trans(pos, 136n, 257n, range, {==}), end, ss)

def decorate.before(+xs: List<&2, U32>, +d: Nat, +lim: Nat, +t: Tree.Tree<U32>, +i: U32, +kind: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  +hu: MNat.le(lim, Lemmas.pow2(32n)), +end: MNat.lt(265n, lim), +range: MNat.le(Nat.add(H.span.len(xs), U32.to_nat(i)), 136n),
  old: H.ReadSpan(xs, t, i)) -> H.ReadSpan(xs, decorate(t, kind), i):
  (sh1, sh2) = shape
  +m = H.oct(11n, t, 146, 0)
  ms = F.span.before.oct(11n, xs, t, d, lim, i, 136, 0, Bound.shape_copy(d, Packed.as_bits(t), sh2),
    hd, hl, hu, range, under(147n, lim, {==}, end), old)
  decorate.spaces(xs, d, lim, m, i, kind, Bound.shape_copy(d, Packed.as_bits(m), F.oct.shape(11n, d, t, 146, 0, sh1)),
    hd, hl, hu, end, range, ms)

def size.length(+f: Nat, +v: U32, +tail: List<&2, U32>) ->
  {H.span.len(H.digits(f, v, tail)) == Nat.add(f, H.span.len(tail)) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      +j = H.span.len(tail)
      Equal.trans(Nat, H.span.len(H.digits(p, U32.shrn(v, 3n), U32.add(48, U32.and(v, 7)) <> tail)), Nat.add(p, 1n+j), 1n+Nat.add(p, j),
        size.length(p, U32.shrn(v, 3n), U32.add(48, U32.and(v, 7)) <> tail), MNat.add_succ(p, j))

def size.range(+xs: List<&2, U32>, h: {H.span.len(xs) == 12n : Nat}) -> MNat.le(Nat.add(H.span.len(xs), 124n), 136n):
  %Equal.sym(Nat, H.span.len(xs), 12n, h) : MNat.le(Nat.add(_, 124n), 136n)
  {==}

def fields.size.after.ids(+d: Nat, +lim: Nat, +a: Tree.Tree<U32>, +size: U32, +kind: U32,
  shape: Bound.shape(d, Packed.as_bits(a)) & Bound.shape(d, Packed.as_bits(a)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  +hu: MNat.le(lim, Lemmas.pow2(32n)), +end: MNat.lt(265n, lim), nul: {Packed.peek(a, 135) == 0 : U32}) ->
  H.ReadSpan(H.digits(11n, size, 0 <> Nil{}), decorate(H.oct(11n, a, 134, size), kind), 124):
  (ash1, ash2) = shape
  +b = H.oct(11n, a, 134, size)
  +sx = H.digits(11n, size, 0 <> Nil{})
  decorate.before(sx, d, lim, b, 124, kind, Bound.shape_copy(d, Packed.as_bits(b), F.oct.shape(11n, d, a, 134, size, ash1)), hd, hl, hu, end,
    size.range(sx, size.length(11n, size, 0 <> Nil{})),
    F.size.write(d, lim, a, 124, size, ash2, hd, hl, hu, under(136n, lim, {==}, end), nul))

def fields.size(+d: Nat, +lim: Nat, +t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n), hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  hu: MNat.le(lim, Lemmas.pow2(32n)), end: MNat.lt(265n, lim), nul: {Packed.peek(ids(t, mode), 135) == 0 : U32}) ->
  H.ReadSpan(H.digits(11n, size, 0 <> Nil{}), fields(t, mode, size, kind), 124):
  +a = ids(t, mode)
  fields.size.after.ids(d, lim, a, size, kind, Bound.shape_copy(d, Packed.as_bits(a), ids.shape(d, t, mode, sh)), hd, hl, hu, end, nul)

def ids.nul.last(+d: Nat, +lim: Nat, +t: Tree.Tree<U32>, sh: Bound.shape(d, Packed.as_bits(t)),
  hd: MNat.lt(d, 32n), hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)), hu: MNat.le(lim, Lemmas.pow2(32n)),
  end: MNat.lt(136n, lim), old: H.ReadSpan(0 <> Nil{}, t, 135)) ->
  H.ReadSpan(0 <> Nil{}, H.oct(7n, t, 122, 0), 135):
  F.span.after.oct(7n, 0 <> Nil{}, t, d, lim, 135, 116, 0, Bound.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu, {==}, end, old)

def ids.nul.middle(+d: Nat, +lim: Nat, +t: Tree.Tree<U32>, shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(lim, Lemmas.pow2(32n)),
  +end: MNat.lt(136n, lim), old: H.ReadSpan(0 <> Nil{}, t, 135)) ->
  H.ReadSpan(0 <> Nil{}, H.oct(7n, H.oct(7n, t, 114, 0), 122, 0), 135):
  (a, b) = shape
  ids.nul.last(d, lim, H.oct(7n, t, 114, 0), F.oct.shape(7n, d, t, 114, 0, a), hd, hl, hu, end,
    F.span.after.oct(7n, 0 <> Nil{}, t, d, lim, 135, 108, 0, Bound.shape_copy(d, Packed.as_bits(t), b), hd, hl, hu, {==}, end, old))

def ids.nul(+d: Nat, +lim: Nat, +t: Tree.Tree<U32>, +mode: U32, shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(lim, Lemmas.pow2(32n)),
  +end: MNat.lt(136n, lim), old: H.ReadSpan(0 <> Nil{}, t, 135)) ->
  H.ReadSpan(0 <> Nil{}, ids(t, mode), 135):
  (a, b) = shape
  +m = H.oct(7n, t, 106, mode)
  ids.nul.middle(d, lim, m, Bound.shape_copy(d, Packed.as_bits(m), F.oct.shape(7n, d, t, 106, mode, a)), hd, hl, hu, end,
    F.span.after.oct(7n, 0 <> Nil{}, t, d, lim, 135, 100, mode, Bound.shape_copy(d, Packed.as_bits(t), b), hd, hl, hu, {==}, end, old))

def patch.before(+xs: List<&2, U32>, +d: Nat, +lim: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  +hu: MNat.le(lim, Lemmas.pow2(32n)), +end: MNat.lt(265n, lim), +range: MNat.le(Nat.add(H.span.len(xs), U32.to_nat(i)), 148n),
  old: H.ReadSpan(xs, t, i)) -> H.ReadSpan(xs, Sum.checksum.tree(t, v), i):
  (a, b) = shape
  +p = Packed.poke(t, 154, 0)
  kept = F.span.before.poke(xs, t, d, lim, i, 154, 0, a, hd, hl, hu,
    MNat.le_trans(Nat.add(H.span.len(xs), U32.to_nat(i)), 148n, 154n, range, {==}), under(155n, lim, {==}, end), old)
  F.span.before.oct(6n, xs, p, d, lim, i, 148, v, Bound.shape_copy(d, Packed.as_bits(p), F.put.shape(d, t, 154, 0, b)),
    hd, hl, hu, range, under(154n, lim, {==}, end), kept)

def patch.size(+d: Nat, +lim: Nat, +t: Tree.Tree<U32>, +size: U32, +v: U32,
  shape: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n), hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  hu: MNat.le(lim, Lemmas.pow2(32n)), end: MNat.lt(265n, lim), old: H.ReadSpan(H.digits(11n, size, 0 <> Nil{}), t, 124)) ->
  {Tar.oct(Tree.reify(U32, Sum.checksum.tree(t, v)), 124, 12) == (Tree.reify(U32, Sum.checksum.tree(t, v)), size, True{}) : Array<U32> & U32 & Bool}:
  +xs = H.digits(11n, size, 0 <> Nil{})
  H.size.read(Sum.checksum.tree(t, v), 124, size, patch.before(xs, d, lim, t, 124, v, Bound.shape_copy(d, Packed.as_bits(t), shape),
    hd, hl, hu, end, MNat.le_trans(Nat.add(H.span.len(xs), 124n), 136n, 148n, size.range(xs, size.length(11n, size, 0 <> Nil{})), {==}), old))

def decorate.kind(+d: Nat, +lim: Nat, +s: Tree.Tree<U32>, +kind: U32,
  sh: Bound.shape(d, Packed.as_bits(s)), hd: MNat.lt(d, 32n), hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  hu: MNat.le(lim, Lemmas.pow2(32n)), end: MNat.lt(265n, lim), byte: {Bytes.b8(kind) == kind : U32}) ->
  {Packed.peek(H.text("ustar\u{0}00", Packed.poke(s, 156, kind), 257), 156) == kind : U32}:
  +p = Packed.poke(s, 156, kind)
  +w = H.text("ustar\u{0}00", p, 257)
  Equal.trans(U32, Packed.peek(w, 156), Packed.peek(p, 156), kind,
    F.text.frame("ustar\u{0}00", p, d, lim, 156, 257, Bound.shape_copy(d, Packed.as_bits(p), F.put.shape(d, s, 156, kind, sh)), hd, hl, hu, {==}, end),
    Equal.trans(U32, Packed.peek(p, 156), Bytes.b8(kind), kind, Packed.poke_same(s, 156, kind), byte))

def fields.kind(+d: Nat, +lim: Nat, +t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n), hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  hu: MNat.le(lim, Lemmas.pow2(32n)), end: MNat.lt(265n, lim), byte: {Bytes.b8(kind) == kind : U32}) ->
  {Packed.peek(fields(t, mode, size, kind), 156) == kind : U32}:
  +a = ids(t, mode)
  +b = H.oct(11n, a, 134, size)
  +m = H.oct(11n, b, 146, 0)
  +s = H.text("        ", m, 148)
  decorate.kind(d, lim, s, kind,
    F.text.shape("        ", d, m, 148, F.oct.shape(11n, d, b, 146, 0, F.oct.shape(11n, d, a, 134, size, ids.shape(d, t, mode, sh)))),
    hd, hl, hu, end, byte)

def decorate.checksum(+d: Nat, +lim: Nat, +m: Tree.Tree<U32>, +kind: U32,
  shape: Bound.shape(d, Packed.as_bits(m)) & Bound.shape(d, Packed.as_bits(m)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  +hu: MNat.le(lim, Lemmas.pow2(32n)), +end: MNat.lt(265n, lim)) ->
  H.ReadSpan(F.text.bytes("        "), H.text("ustar\u{0}00", Packed.poke(H.text("        ", m, 148), 156, kind), 257), 148):
  (a, b) = shape
  +s = H.text("        ", m, 148)
  span.poke.text(F.text.bytes("        "), d, lim, s, 148, 156, kind, 257, "ustar\u{0}00",
    Bound.shape_copy(d, Packed.as_bits(s), F.text.shape("        ", d, m, 148, a)), hd, hl, hu,
    {==}, under(157n, lim, {==}, end), {==}, end,
    F.text.reads("        ", m, d, lim, 148, Bound.shape_copy(d, Packed.as_bits(m), b), hd, hl, hu, under(156n, lim, {==}, end)))

def patch.kind(+d: Nat, +lim: Nat, +t: Tree.Tree<U32>, +kind: U32, +v: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  +hu: MNat.le(lim, Lemmas.pow2(32n)), +end: MNat.lt(157n, lim),
  byte: {Packed.peek(t, 156) == kind : U32}) -> H.ReadSpan(kind <> Nil{}, Sum.checksum.tree(t, v), 156):
  (a, b) = shape
  +p = Packed.poke(t, 154, 0)
  kept = F.span.descend(kind <> Nil{}, t, d, lim, 154, 156, 0, Bound.shape_copy(d, Packed.as_bits(t), a), hd, hl, hu, {==}, end, (byte, Unit{}))
  F.span.after.oct(6n, kind <> Nil{}, p, d, lim, 156, 148, v,
    Bound.shape_copy(d, Packed.as_bits(p), F.put.shape(d, t, 154, 0, b)), hd, hl, hu, {==}, end, kept)

def fields.checksum(+d: Nat, +lim: Nat, +t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n), hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  hu: MNat.le(lim, Lemmas.pow2(32n)), end: MNat.lt(265n, lim)) ->
  H.ReadSpan(F.text.bytes("        "), fields(t, mode, size, kind), 148):
  +a = ids(t, mode)
  +b = H.oct(11n, a, 134, size)
  +m = H.oct(11n, b, 146, 0)
  decorate.checksum(d, lim, m, kind,
    Bound.shape_copy(d, Packed.as_bits(m), F.oct.shape(11n, d, b, 146, 0, F.oct.shape(11n, d, a, 134, size, ids.shape(d, t, mode, sh)))),
    hd, hl, hu, end)

def block.sum(+t: Tree.Tree<U32>) ->
  {Tar.bsum(Tree.reify(U32, t), 0) == (Tree.reify(U32, t), H.sum(128n, t, 0, 0)) : Array<U32> & U32}:
  H.sum.go(128n, t, 0, 0)

def block.build(+t: Tree.Tree<U32>) ->
  {Tar.hdr.ck(Tar.bsum(Tree.reify(U32, t), 0)) == Tree.reify(U32, Sum.checksum.tree(t, H.sum(128n, t, 0, 0))) : Array<U32>}:
  +ck = H.sum(128n, t, 0, 0)
  %Equal.sym(Array<U32> & U32, Tar.bsum(Tree.reify(U32, t), 0), (Tree.reify(U32, t), ck), block.sum(t)) :
    {Tar.hdr.ck(_) == Tree.reify(U32, Sum.checksum.tree(t, ck)) : Array<U32>}
  Sum.checksum.actual(t, ck)

def header.built(-src: Array<U32>, +t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32) ->
  {Tar.hdr.of(mode, size, kind, (src, Tree.reify(U32, t))) ==
    (src, Bytes.Bytes{512, Tree.reify(U32, Sum.checksum.tree(fields(t, mode, size, kind), H.sum(128n, fields(t, mode, size, kind), 0, 0)))}) : Array<U32> & Bytes.Bytes}:
  +pre = fields(t, mode, size, kind)
  +v = H.sum(128n, pre, 0, 0)
  %Equal.sym(Array<U32>, Tar.hdr.fields(mode, size, kind, Tree.reify(U32, t)), Tree.reify(U32, pre), fields.write(t, mode, size, kind)) :
    {(src, Bytes.Bytes{512, Tar.hdr.ck(Tar.bsum(_, 0))}) ==
      (src, Bytes.Bytes{512, Tree.reify(U32, Sum.checksum.tree(pre, v))}) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Array<U32>, Tar.hdr.ck(Tar.bsum(Tree.reify(U32, pre), 0)), Tree.reify(U32, Sum.checksum.tree(pre, v)), block.build(pre)) :
    {(src, Bytes.Bytes{512, _}) == (src, Bytes.Bytes{512, Tree.reify(U32, Sum.checksum.tree(pre, v))}) : Array<U32> & Bytes.Bytes}
  {==}

def span.byte(+t: Tree.Tree<U32>, +i: U32, +v: U32, h: H.ReadSpan(v <> Nil{}, t, i)) ->
  {Packed.peek(t, i) == v : U32}:
  (at, done) = h
  at

def patch.trailer(+d: Nat, +lim: Nat, +t: Tree.Tree<U32>, +v: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(lim, Nat.mul(Lemmas.pow2(d), 4n)),
  +hu: MNat.le(lim, Lemmas.pow2(32n)), +end: MNat.lt(156n, lim),
  byte: {Packed.peek(t, 155) == 32 : U32}) -> {Packed.peek(Sum.checksum.tree(t, v), 155) == 32 : U32}:
  (a, b) = shape
  +p = Packed.poke(t, 154, 0)
  kept = F.span.descend(32 <> Nil{}, t, d, lim, 154, 155, 0, Bound.shape_copy(d, Packed.as_bits(t), a), hd, hl, hu, {==}, end, (byte, Unit{}))
  span.byte(Sum.checksum.tree(t, v), 155, 32, F.span.after.oct(6n, 32 <> Nil{}, p, d, lim, 155, 148, v,
    Bound.shape_copy(d, Packed.as_bits(p), F.put.shape(d, t, 154, 0, b)), hd, hl, hu, {==}, end, kept))

def space.bytes() -> List<&2, U32>:
  32 <> 32 <> 32 <> 32 <> Nil{}

def spaces.split(+t: Tree.Tree<U32>, h: H.ReadSpan(F.text.bytes("        "), t, 148)) ->
  H.ReadSpan(space.bytes(), t, 148) & H.ReadSpan(space.bytes(), t, 152):
  (a, b, c, d, tail) = h
  ((a, b, c, d, Unit{}), tail)

def spaces.last(+t: Tree.Tree<U32>, h: H.ReadSpan(space.bytes(), t, 152)) ->
  {Packed.peek(t, 155) == 32 : U32}:
  (a, b, c, d, tail) = h
  d
