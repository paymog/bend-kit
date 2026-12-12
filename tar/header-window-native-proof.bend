import Base
import ./header-emitted-proof.bend as E
import ./header-proof.bend as H
import ./header-relocate-proof.bend as R
import ./header-roundtrip-proof.bend as Read
import ./header-window-span-proof.bend as S
import ./tar.bend as Tar
import ./window-proof.bend as W
import ./window-relocate-proof.bend as Rel
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def WordView(+f: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32) -> Data:
  {W.window(0n, Nat.mul(f, 4n), M.bytes_of(a)) == W.window(Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n), Nat.mul(f, 4n), M.bytes_of(b)) : String}

def ByteView(+m: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32) -> Data:
  {W.window(0n, m, M.bytes_of(a)) == W.window(U32.to_nat(p), m, M.bytes_of(b)) : String}

def word_view(+m: Nat, +f: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, len: {m == Nat.mul(f, 4n) : Nat},
    start: {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat}, raw: ByteView(m, a, b, p)) -> WordView(f, a, b, p):
  %len : {W.window(0n, _, M.bytes_of(a)) == W.window(Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n), _, M.bytes_of(b)) : String}
  %start : {W.window(0n, m, M.bytes_of(a)) == W.window(_, m, M.bytes_of(b)) : String}
  raw

def words(+f: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +da: Nat, +db: Nat,
    sa: Shape.shape(da, Packed.as_bits(a)) & Shape.shape(da, Packed.as_bits(a)), sb: Shape.shape(db, Packed.as_bits(b)) & Shape.shape(db, Packed.as_bits(b)),
    +ha: N.lt(da, 31n), +hb: N.lt(db, 31n), +ma: N.le(L.pow2(da), L.pow2(32n)), +mb: N.le(L.pow2(db), L.pow2(32n)),
    +fa: N.le(Nat.add(f, 0n), L.pow2(da)), +fb: N.le(Nat.add(f, U32.to_nat(U32.shrn(p, 2n))), L.pow2(db)),
    view: WordView(f, a, b, p)) -> R.Words(f, a, b, 0, U32.shrn(p, 2n)):
  Rel.words_loop(f, f, 0n, da, db, a, b, 0, U32.shrn(p, 2n), sa, sb, ha, hb, ma, mb, fa, fb, N.le_refl(f), view)

def from_views(+f: Nat, +m: Nat, +n: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +ck: U32, +sz: U32, +kind: U32, +da: Nat, +db: Nat,
    +fuel: {f == 128n : Nat},
    +ha: N.lt(da, 31n), +hb: N.lt(db, 31n),
    +ma: N.le(Nat.mul(L.pow2(da), 4n), L.pow2(32n)), +mb: N.le(Nat.mul(L.pow2(db), 4n), L.pow2(32n)),
    +wa: N.le(L.pow2(da), L.pow2(32n)), +wb: N.le(L.pow2(db), L.pow2(32n)),
    +fa: N.le(Nat.add(f, 0n), L.pow2(da)), +fb: N.le(Nat.add(f, U32.to_nat(U32.shrn(p, 2n))), L.pow2(db)),
    +ba: N.le(Nat.add(m, 0n), Nat.mul(L.pow2(da), 4n)), +bb: N.le(Nat.add(m, U32.to_nat(p)), Nat.mul(L.pow2(db), 4n)),
    +l37: N.lt(U32.to_nat(37), f), +l38: N.lt(U32.to_nat(38), f), +l124: N.lt(U32.to_nat(124), m), +l148: N.lt(U32.to_nat(148), m), +l156: N.lt(U32.to_nat(156), m),
    +s124: N.le(Nat.add(U32.to_nat(124), 12n), m), +s148: N.le(Nat.add(U32.to_nat(148), 8n), m),
    ax: Shape.shape(da, Packed.as_bits(a)) & Shape.shape(da, Packed.as_bits(a)) & Shape.shape(da, Packed.as_bits(a)) & Shape.shape(da, Packed.as_bits(a)) & Shape.shape(da, Packed.as_bits(a)) & Shape.shape(da, Packed.as_bits(a)),
    bx: Shape.shape(db, Packed.as_bits(b)) & Shape.shape(db, Packed.as_bits(b)) & Shape.shape(db, Packed.as_bits(b)) & Shape.shape(db, Packed.as_bits(b)) & Shape.shape(db, Packed.as_bits(b)) & Shape.shape(db, Packed.as_bits(b)),
    +word_view: WordView(f, a, b, p), +byte_view: ByteView(m, a, b, p), ev: E.Evidence(f, a, ck, sz, kind)) ->
    Read.HeaderRead(n, b, H.sum(f, a, 0, 0), sz, kind, Tar.hdr.read(Bytes.Bytes{n, Tree.reify(U32, b)}, p)):
  (a0, a1, a2, a3, a5, a6) = ax
  (b0, b1, b2, b3, b5, b6) = bx
  +q = U32.shrn(p, 2n)
  R.read(f, n, a, b, p, ck, sz, kind, fuel, words(f, a, b, p, da, db, Shape.shape_copy(da, Packed.as_bits(a), a0), Shape.shape_copy(db, Packed.as_bits(b), b0), ha, hb, wa, wb, fa, fb, word_view),
    S.word(f, 0, q, 37, da, db, a, b, a1, b1, ha, hb, wa, wb, fa, fb, l37, word_view),
    S.word(f, 0, q, 38, da, db, a, b, a2, b2, ha, hb, wa, wb, fa, fb, l38, word_view),
    S.span(m, 8n, 0, p, 148, da, db, a, b, Shape.shape_copy(da, Packed.as_bits(a), a3), Shape.shape_copy(db, Packed.as_bits(b), b3), ha, hb, ma, mb, ba, bb, l148, s148, byte_view),
    S.span(m, 12n, 0, p, 124, da, db, a, b, Shape.shape_copy(da, Packed.as_bits(a), a5), Shape.shape_copy(db, Packed.as_bits(b), b5), ha, hb, ma, mb, ba, bb, l124, s124, byte_view),
    S.byte(m, 0, p, 156, da, db, a, b, a6, b6, ha, hb, ma, mb, ba, bb, l156, byte_view), ev)
