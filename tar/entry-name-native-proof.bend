import Base
import ./archive-entries-proof.bend as Entry
import ./cursor-source-proof.bend as C
import ./entry-readback-proof.bend as R
import ./name-read-proof.bend as Name
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def copied_name(+p: U32, +n: U32, +t: Tree.Tree<U32>, +s: Tree.Tree<U32>,
    read: Name.NameRead(n, p, t, Tar.header.name(Tree.reify(U32, t), p)),
    copy: {Packed.copy(n, t, Packed.alloc(n), p, 0) == s : Tree.Tree<U32>}) ->
    {Tar.header.name(Tree.reify(U32, t), p) == (Tree.reify(U32, t), Entry.bytes(n, s)) : Array<U32> & Bytes.Bytes}:
  %copy : {Tar.header.name(Tree.reify(U32, t), p) == (Tree.reify(U32, t), Entry.bytes(n, _)) : Array<U32> & Bytes.Bytes}
  read

def short(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +n: U32, +s: Tree.Tree<U32>,
    before: {U32.sub(U32.add(p, 512), 512) == p : U32},
    read: Name.NameRead(n, p, t, Tar.header.name(Tree.reify(U32, t), p)),
    copy: {Packed.copy(n, t, Packed.alloc(n), p, 0) == s : Tree.Tree<U32>}) ->
    {Tar.entry.name(C.cursor(len, t, U32.add(p, 512), lo, hi), None{}) ==
      (C.cursor(len, t, U32.add(p, 512), lo, hi), Entry.bytes(n, s)) : Bytes.Cursor & Bytes.Bytes}:
  +q = U32.add(p, 512)
  R.named(len, t, q, lo, hi, Entry.bytes(n, s),
    (%Equal.sym(U32, U32.sub(q, 512), p, before) : {Tar.header.name(Tree.reify(U32, t), _) == (Tree.reify(U32, t), Entry.bytes(n, s)) : Array<U32> & Bytes.Bytes};
     copied_name(p, n, t, s, read, copy)))
