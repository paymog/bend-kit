import Base
import ./archive-entries-proof.bend as Model
import ./archive-replay-proof.bend as Replay
import ./cursor-source-proof.bend as C
import ./tar.bend as Tar
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def blank() -> Tar.Pax:
  Tar.Pax{None{}, None{}}

def path(+n: U32, +s: Tree.Tree<U32>) -> Tar.Pax:
  Tar.Pax{Some{Model.bytes(n, s)}, None{}}

def entry(+count: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +next: U32, -pax: Tar.Pax,
    +x: Model.Entry, +acc: List<&2, Model.Entry>, -out: List<&1, Tar.Entry>,
    step: {Tar.step(C.cursor(len, t, p, 0, len), pax, Model.entries(acc)) ==
      (C.cursor(len, t, next, 0, len), Tar.SHead{blank(), Model.entries(Con{x, acc})}) : Bytes.Cursor & Tar.St},
    tail: Replay.Replay(count, len, t, next, blank(), Model.entries(Con{x, acc}), out)) -> Replay.Replay(1n+count, len, t, p, pax, Model.entries(acc), out):
  (next, blank(), Model.entries(Con{x, acc}), step, tail)

def pax_entry(+count: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +mid: U32, +next: U32, +n: U32, +s: Tree.Tree<U32>,
    +x: Model.Entry, +acc: List<&2, Model.Entry>, -out: List<&1, Tar.Entry>,
    extension: {Tar.step(C.cursor(len, t, p, 0, len), blank(), Model.entries(acc)) ==
      (C.cursor(len, t, mid, 0, len), Tar.SHead{path(n, s), Model.entries(acc)}) : Bytes.Cursor & Tar.St},
    step: {Tar.step(C.cursor(len, t, mid, 0, len), path(n, s), Model.entries(acc)) ==
      (C.cursor(len, t, next, 0, len), Tar.SHead{blank(), Model.entries(Con{x, acc})}) : Bytes.Cursor & Tar.St},
    tail: Replay.Replay(count, len, t, next, blank(), Model.entries(Con{x, acc}), out)) -> Replay.Replay(2n+count, len, t, p, blank(), Model.entries(acc), out):
  (mid, path(n, s), Model.entries(acc), extension, entry(count, len, t, mid, next, path(n, s), x, acc, out, step, tail))

def reversed(+len: U32, +t: Tree.Tree<U32>, +p: U32, -acc: List<&1, Tar.Entry>,
    end: {Tar.step(C.cursor(len, t, p, 0, len), blank(), acc) ==
      (C.cursor(len, t, U32.add(U32.add(p, 512), 512), 0, len), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}) ->
    Replay.Replay(0n, len, t, p, blank(), acc, List.reverse.go(&1, Tar.Entry, acc, Nil{})):
  ({==}, end, {==})
