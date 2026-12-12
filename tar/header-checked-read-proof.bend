import Base
import ./tar.bend as Tar
import ./header-roundtrip-proof.bend as R
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def read(+n: U32, +r: Tree.Tree<U32>, +i: U32, +ck: U32, +s: U32, +sz: U32, +kind: U32,
    good: {U32.is_eq(ck, R.Revised(s, r, i)) == True{} : Bool}, nz: {U32.is_eq(s, 0) == False{} : Bool},
    sum: {Tar.bsum(Tree.reify(U32, r), U32.shrn(i, 2n)) == (Tree.reify(U32, r), s) : Array<U32> & U32},
    checksum: {Tar.oct(Tree.reify(U32, r), U32.add(i, 148), 8) == (Tree.reify(U32, r), ck, True{}) : Array<U32> & U32 & Bool},
    size: {Tar.oct(Tree.reify(U32, r), U32.add(i, 124), 12) == (Tree.reify(U32, r), sz, True{}) : Array<U32> & U32 & Bool},
    ty: {Packed.peek(r, U32.add(i, 156)) == kind : U32}) ->
    R.HeaderRead(n, r, s, sz, kind, Tar.hdr.read(Bytes.Bytes{n, Tree.reify(U32, r)}, i)):
  fields : R.HeaderRead(n, r, s, sz, kind, Tar.hdr.valid(True{}, n, i, s, Tree.reify(U32, r))) =
    R.size.read(n, r, i, s, sz, kind, size, ty)
  checked : R.HeaderRead(n, r, s, sz, kind, Tar.hdr.check(n, i, s, (Tree.reify(U32, r), ck, True{}))) =
    R.accepted(n, r, i, s, sz, kind, ck, good, fields)
  full : R.HeaderRead(n, r, s, sz, kind, Tar.hdr.zero(False{}, n, i, s, Tree.reify(U32, r))) =
    R.checksum.read(n, r, i, s, sz, kind, ck, checksum, checked)
  R.header.read(n, r, i, s, sz, kind, sum, nz, full)
