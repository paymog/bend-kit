import Base
import ./tar.bend as Tar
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
