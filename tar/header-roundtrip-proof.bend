import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ./checksum-proof.bend as Sum
import ./checksum-frame-proof.bend as CK
import ../bits/array-proof.bend as Bound
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def HeaderRead(+n: U32, +t: Tree.Tree<U32>, +s: U32, +sz: U32, +kind: U32, -r: Bytes.Bytes & Maybe<&2, Tar.Hdr>) -> Type:
  {r == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{Tar.Hdr{s, True{}, sz, True{}, kind}}) : Bytes.Bytes & Maybe<&2, Tar.Hdr>}

def kind.read(+n: U32, +t: Tree.Tree<U32>, +i: U32, +s: U32, +sz: U32, +kind: U32,
  h: {Packed.peek(t, U32.add(i, 156)) == kind : U32}) ->
  HeaderRead(n, t, s, sz, kind, Tar.hdr.size(n, i, s, True{}, (Tree.reify(U32, t), sz, True{}))):
  +k = U32.add(i, 156)
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), k), (Tree.reify(U32, t), Packed.peek(t, k)), Hub.peek(t, k)) :
    HeaderRead(n, t, s, sz, kind, Tar.hdr.kind(n, s, True{}, sz, True{}, _))
  %Equal.sym(U32, Packed.peek(t, k), kind, h) : HeaderRead(n, t, s, sz, kind, Tar.hdr.kind(n, s, True{}, sz, True{}, (Tree.reify(U32, t), _)))
  {==}

def size.read(+n: U32, +t: Tree.Tree<U32>, +i: U32, +s: U32, +sz: U32, +kind: U32,
  size: {Tar.oct(Tree.reify(U32, t), U32.add(i, 124), 12) == (Tree.reify(U32, t), sz, True{}) : Array<U32> & U32 & Bool},
  ty: {Packed.peek(t, U32.add(i, 156)) == kind : U32}) ->
  HeaderRead(n, t, s, sz, kind, Tar.hdr.valid(True{}, n, i, s, Tree.reify(U32, t))):
  %Equal.sym(Array<U32> & U32 & Bool, Tar.oct(Tree.reify(U32, t), U32.add(i, 124), 12), (Tree.reify(U32, t), sz, True{}), size) :
    HeaderRead(n, t, s, sz, kind, Tar.hdr.size(n, i, s, True{}, _))
  kind.read(n, t, i, s, sz, kind, ty)

def Revised(+sum: U32, +t: Tree.Tree<U32>, +i: U32) -> U32:
  +word = U32.shrn(i, 2n)
  U32.add(U32.sub(U32.sub(sum, Tar.wsum(Tree.read(U32, t, U32.add(word, 37)))), Tar.wsum(Tree.read(U32, t, U32.add(word, 38)))), 256)

def accepted(+n: U32, +t: Tree.Tree<U32>, +i: U32, +s: U32, +sz: U32, +kind: U32, +ck: U32,
  valid: {U32.is_eq(ck, Revised(s, t, i)) == True{} : Bool},
  facts: HeaderRead(n, t, s, sz, kind, Tar.hdr.valid(True{}, n, i, s, Tree.reify(U32, t)))) ->
  HeaderRead(n, t, s, sz, kind, Tar.hdr.check(n, i, s, (Tree.reify(U32, t), ck, True{}))):
  +j = U32.add(U32.shrn(i, 2n), 37)
  +k = U32.add(U32.shrn(i, 2n), 38)
  %Tree.tree_get(U32, t, j) : HeaderRead(n, t, s, sz, kind, Tar.hdr.ck2(n, i, s, ck, True{}, _))
  %Tree.tree_get(U32, t, k) : HeaderRead(n, t, s, sz, kind, Tar.hdr.ck3(n, i, s, ck, True{}, Tar.wsum(Tree.read(U32, t, j)), _))
  %Equal.sym(Bool, U32.is_eq(ck, Revised(s, t, i)), True{}, valid) :
    HeaderRead(n, t, s, sz, kind, Tar.hdr.valid(_, n, i, s, Tree.reify(U32, t)))
  facts

def checksum.read(+n: U32, +t: Tree.Tree<U32>, +i: U32, +s: U32, +sz: U32, +kind: U32, +ck: U32,
  checksum: {Tar.oct(Tree.reify(U32, t), U32.add(i, 148), 8) == (Tree.reify(U32, t), ck, True{}) : Array<U32> & U32 & Bool},
  facts: HeaderRead(n, t, s, sz, kind, Tar.hdr.check(n, i, s, (Tree.reify(U32, t), ck, True{})))) ->
  HeaderRead(n, t, s, sz, kind, Tar.hdr.zero(False{}, n, i, s, Tree.reify(U32, t))):
  %Equal.sym(Array<U32> & U32 & Bool, Tar.oct(Tree.reify(U32, t), U32.add(i, 148), 8), (Tree.reify(U32, t), ck, True{}), checksum) :
    HeaderRead(n, t, s, sz, kind, Tar.hdr.check(n, i, s, _))
  facts

def header.read(+n: U32, +t: Tree.Tree<U32>, +i: U32, +s: U32, +sz: U32, +kind: U32,
  total: {Tar.bsum(Tree.reify(U32, t), U32.shrn(i, 2n)) == (Tree.reify(U32, t), s) : Array<U32> & U32},
  nonzero: {U32.is_eq(s, 0) == False{} : Bool},
  facts: HeaderRead(n, t, s, sz, kind, Tar.hdr.zero(False{}, n, i, s, Tree.reify(U32, t)))) ->
  HeaderRead(n, t, s, sz, kind, Tar.hdr.read(Bytes.Bytes{n, Tree.reify(U32, t)}, i)):
  %Equal.sym(Array<U32> & U32, Tar.bsum(Tree.reify(U32, t), U32.shrn(i, 2n)), (Tree.reify(U32, t), s), total) :
    HeaderRead(n, t, s, sz, kind, Tar.hdr.sum(n, i, _))
  %Equal.sym(Bool, U32.is_eq(s, 0), False{}, nonzero) : HeaderRead(n, t, s, sz, kind, Tar.hdr.zero(_, n, i, s, Tree.reify(U32, t)))
  facts

def outside.fixed(+d: Nat, +t: Tree.Tree<U32>, +v: U32, shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +h: MNat.le(128n, Lemmas.pow2(d)), +hu: MNat.lt(128n, Lemmas.pow2(32n))) ->
  {Sum.outside.sum(t) == Sum.outside.sum(Sum.checksum.tree(t, v)) : Nat}:
  (a, b) = shape
  +r = Sum.checksum.tree(t, v)
  +h38 = MNat.lt_of_lt_of_le(38n, 128n, Lemmas.pow2(d), {==}, h)
  +p = Sum.plain.same(37n, t, r, 0, CK.words.outside(37n, CK.Before{}, d, 128n, t, v, 0,
    Bound.shape_copy(d, Packed.as_bits(t), a), hd, h, hu, h38, {==}, {==}))
  +q = Sum.plain.same(89n, t, r, 39, CK.words.outside(89n, CK.After{}, d, 128n, t, v, 39,
    Bound.shape_copy(d, Packed.as_bits(t), b), hd, h, hu, h38, {==}, {==}))
  Equal.cong2(Nat, Nat, Nat, x => y => Nat.add(x, y), Sum.plain.sum(37n, t, 0), Sum.plain.sum(37n, r, 0),
    Sum.plain.sum(89n, t, 39), Sum.plain.sum(89n, r, 39), p, q)
