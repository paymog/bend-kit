import Base
import ./archive-entries-proof.bend as Entry
import ./cursor-source-proof.bend as C
import ./entry-readback-proof.bend as R
import ./name-read-proof.bend as Name
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def pack_name(+n: U32, r: Array<U32> & Array<U32>) -> Array<U32> & Bytes.Bytes:
  (a, b) = r
  (a, Bytes.Bytes{n, b})

def copied_name(+p: U32, +n: U32, +t: Tree.Tree<U32>, +s: Tree.Tree<U32>,
    read: Name.NameRead(n, p, t, Tar.header.name(Tree.reify(U32, t), p)),
    copy: {Bytes.copy(n, Tree.reify(U32, t), Bytes.alloc(n), p, 0) == (Tree.reify(U32, t), Tree.reify(U32, s)) : Array<U32> & Array<U32>}) ->
    {Tar.header.name(Tree.reify(U32, t), p) == (Tree.reify(U32, t), Entry.bytes(n, s)) : Array<U32> & Bytes.Bytes}:
  -a = Tree.reify(U32, t)
  +z = Packed.alloc(n)
  -b = Tree.reify(U32, Packed.copy(n, t, z, p, 0))
  -r = Tree.reify(U32, s)
  out : {(a, b) == (a, r) : Array<U32> & Array<U32>} =
    (%Hub.copy_bridge(n, t, z, p, 0) : {_ == (a, r) : Array<U32> & Array<U32>};
     %Equal.sym(Array<U32>, Tree.reify(U32, z), Bytes.alloc(n), Hub.alloc.model(n)) : {Bytes.copy(n, a, _, p, 0) == (a, r) : Array<U32> & Array<U32>};
     copy)
  Equal.trans(Array<U32> & Bytes.Bytes, Tar.header.name(a, p), (a, Bytes.Bytes{n, b}), (a, Entry.bytes(n, s)), read,
    Equal.cong(Array<U32> & Array<U32>, Array<U32> & Bytes.Bytes, x => pack_name(n, x), (a, b), (a, r), out))

def short(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +n: U32, +s: Tree.Tree<U32>,
    before: {U32.sub(U32.add(p, 512), 512) == p : U32},
    read: Name.NameRead(n, p, t, Tar.header.name(Tree.reify(U32, t), p)),
    copy: {Bytes.copy(n, Tree.reify(U32, t), Bytes.alloc(n), p, 0) == (Tree.reify(U32, t), Tree.reify(U32, s)) : Array<U32> & Array<U32>}) ->
    {Tar.entry.name(C.cursor(len, t, U32.add(p, 512), lo, hi), None{}) ==
      (C.cursor(len, t, U32.add(p, 512), lo, hi), Entry.bytes(n, s)) : Bytes.Cursor & Bytes.Bytes}:
  +q = U32.add(p, 512)
  R.named(len, t, q, lo, hi, Entry.bytes(n, s),
    (%Equal.sym(U32, U32.sub(q, 512), p, before) : {Tar.header.name(Tree.reify(U32, t), _) == (Tree.reify(U32, t), Entry.bytes(n, s)) : Array<U32> & Bytes.Bytes};
     copied_name(p, n, t, s, read, copy)))
