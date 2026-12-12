import Base
import ./archive-copy-proof.bend as A
import ./archive-window-copy-proof.bend as Copy
import ./window-proof.bend as W
import ./tar.bend as Tar
import ./cursor-source-proof.bend as Cur
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def named(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, -name: Bytes.Bytes,
    read: {Tar.header.name(Tree.reify(U32, t), U32.sub(p, 512)) == (Tree.reify(U32, t), name) : Array<U32> & Bytes.Bytes}) ->
    {Tar.entry.name(Cur.cursor(len, t, p, lo, hi), None{}) == (Cur.cursor(len, t, p, lo, hi), name) : Bytes.Cursor & Bytes.Bytes}:
  %Equal.sym(Array<U32> & Bytes.Bytes, Tar.header.name(Tree.reify(U32, t), U32.sub(p, 512)), (Tree.reify(U32, t), name), read) :
    {Tar.entry.named(len, p, lo, hi, _) == (Cur.cursor(len, t, p, lo, hi), name) : Bytes.Cursor & Bytes.Bytes}
  {==}

def pax_name(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, -name: Bytes.Bytes) ->
    {Tar.entry.name(Cur.cursor(len, t, p, lo, hi), Some{name}) == (Cur.cursor(len, t, p, lo, hi), name) : Bytes.Cursor & Bytes.Bytes}:
  {==}

def directory(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, path: Maybe<&1, Bytes.Bytes>, -name: Bytes.Bytes, acc: List<&1, Tar.Entry>,
    name_read: {Tar.entry.name(Cur.cursor(len, t, p, lo, hi), path) == (Cur.cursor(len, t, p, lo, hi), name) : Bytes.Cursor & Bytes.Bytes}) ->
    {Tar.step.type(53, Cur.cursor(len, t, p, lo, hi), 0, Tar.Pax{path, None{}}, acc) ==
      (Cur.cursor(len, t, p, lo, hi), Tar.SHead{Tar.Pax{None{}, None{}}, Con{Tar.Dir{name}, acc}}) : Bytes.Cursor & Tar.St}:
  %Equal.sym(Bytes.Cursor & Bytes.Bytes, Tar.entry.name(Cur.cursor(len, t, p, lo, hi), path), (Cur.cursor(len, t, p, lo, hi), name), name_read) :
    {Tar.dir.name(acc, _) == (Cur.cursor(len, t, p, lo, hi), Tar.SHead{Tar.Pax{None{}, None{}}, Con{Tar.Dir{name}, acc}}) : Bytes.Cursor & Tar.St}
  {==}

def file(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +size: U32, path: Maybe<&1, Bytes.Bytes>, -name: Bytes.Bytes,
    -data: Array<U32>, acc: List<&1, Tar.Entry>,
    name_read: {Tar.entry.name(Cur.cursor(len, t, p, lo, hi), path) == (Cur.cursor(len, t, p, lo, hi), name) : Bytes.Cursor & Bytes.Bytes},
    copied: {Bytes.copy(size, Tree.reify(U32, t), Bytes.alloc(size), p, 0) == (Tree.reify(U32, t), data) : Array<U32> & Array<U32>}) ->
    {Tar.step.type(48, Cur.cursor(len, t, p, lo, hi), size, Tar.Pax{path, None{}}, acc) ==
      (Cur.cursor(len, t, p, lo, hi), Tar.SHead{Tar.Pax{None{}, None{}}, Con{Tar.File{name, Bytes.Bytes{size, data}}, acc}}) : Bytes.Cursor & Tar.St}:
  %Equal.sym(Bytes.Cursor & Bytes.Bytes, Tar.entry.name(Cur.cursor(len, t, p, lo, hi), path), (Cur.cursor(len, t, p, lo, hi), name), name_read) :
    {Tar.file.name(size, acc, _) == (Cur.cursor(len, t, p, lo, hi), Tar.SHead{Tar.Pax{None{}, None{}}, Con{Tar.File{name, Bytes.Bytes{size, data}}, acc}}) : Bytes.Cursor & Tar.St}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(size, Tree.reify(U32, t), Bytes.alloc(size), p, 0), (Tree.reify(U32, t), data), copied) :
    {Tar.file.data(len, p, lo, hi, size, name, acc, _) == (Cur.cursor(len, t, p, lo, hi), Tar.SHead{Tar.Pax{None{}, None{}}, Con{Tar.File{name, Bytes.Bytes{size, data}}, acc}}) : Bytes.Cursor & Tar.St}
  {==}

def pax(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +size: U32, -name: Bytes.Bytes, acc: List<&1, Tar.Entry>,
    parsed: {Tar.pr.parse(Cur.cursor(len, t, p, lo, hi), Tar.Pax{None{}, None{}}) ==
      (Cur.cursor(len, t, hi, lo, hi), Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}) ->
    {Tar.step.type(120, Cur.cursor(len, t, p, lo, hi), size, Tar.Pax{None{}, None{}}, acc) ==
      (Cur.cursor(len, t, hi, lo, hi), Tar.SHead{Tar.Pax{Some{name}, None{}}, acc}) : Bytes.Cursor & Tar.St}:
  %Equal.sym(Bytes.Cursor & Maybe<&1, Tar.Pax>, Tar.pr.parse(Cur.cursor(len, t, p, lo, hi), Tar.Pax{None{}, None{}}),
    (Cur.cursor(len, t, hi, lo, hi), Some{Tar.Pax{Some{name}, None{}}}), parsed) :
    {Tar.step.pax(acc, _) == (Cur.cursor(len, t, hi, lo, hi), Tar.SHead{Tar.Pax{Some{name}, None{}}, acc}) : Bytes.Cursor & Tar.St}
  {==}

def file_window(+len: U32, +t: Tree.Tree<U32>, +p: U32, +size: U32, +data: Tree.Tree<U32>, +limit: Nat,
    path: Maybe<&1, Bytes.Bytes>, -name: Bytes.Bytes, acc: List<&1, Tar.Entry>,
    ca: A.Canonical(len, t), cb: A.Canonical(size, data),
    ra: N.lt(Nat.add(U32.to_nat(len), 3n), limit), rb: N.lt(Nat.add(U32.to_nat(size), 3n), limit), hu: N.le(limit, L.pow2(32n)),
    fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(size)), U32.to_nat(len)),
    wire: {W.window(U32.to_nat(p), U32.to_nat(size), A.content(len, t)) == A.content(size, data) : String},
    named: {Tar.entry.name(Cur.cursor(len, t, p, p, U32.add(p, size)), path) == (Cur.cursor(len, t, p, p, U32.add(p, size)), name) : Bytes.Cursor & Bytes.Bytes}) ->
    {Tar.step.type(48, Cur.cursor(len, t, p, p, U32.add(p, size)), size, Tar.Pax{path, None{}}, acc) ==
      (Cur.cursor(len, t, p, p, U32.add(p, size)), Tar.SHead{Tar.Pax{None{}, None{}}, Con{Tar.File{name, Bytes.Bytes{size, Tree.reify(U32, data)}}, acc}}) : Bytes.Cursor & Tar.St}:
  file(len, t, p, p, U32.add(p, size), size, path, name, Tree.reify(U32, data), acc, named,
    Copy.copy(len, t, p, size, data, ca, cb, limit, ra, rb, hu, fit, wire))
