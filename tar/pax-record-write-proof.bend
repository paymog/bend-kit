import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ./pax-decimal-proof.bend as Dec
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def prefix(+len: U32, +d: U32) -> Tree.Tree<U32>:
  Dec.put(U32.to_nat(d), Packed.alloc(len), U32.sub(d, 1), len)

def text(+len: U32, +d: U32) -> Tree.Tree<U32>:
  H.text(" path=", prefix(len, d), d)

def shell(+len: U32, +d: U32) -> Tree.Tree<U32>:
  Packed.poke(text(len, d), U32.sub(len, 1), 10)

def tree(+nl: U32, +len: U32, +d: U32, +src: Tree.Tree<U32>) -> Tree.Tree<U32>:
  Packed.copy(nl, src, shell(len, d), 0, U32.add(d, 6))

def shell.native(+len: U32, +d: U32) ->
    {Bytes.poke(Tar.put.str(" path=", Tar.dec.put(U32.to_nat(d), Bytes.alloc(len), U32.sub(d, 1), len), d), U32.sub(len, 1), 10) == Tree.reify(U32, shell(len, d)) : Array<U32>}:
  %Hub.alloc.model(len) :
    {Bytes.poke(Tar.put.str(" path=", Tar.dec.put(U32.to_nat(d), _, U32.sub(d, 1), len), d), U32.sub(len, 1), 10) == Tree.reify(U32, shell(len, d)) : Array<U32>}
  %Equal.sym(Array<U32>, Tar.dec.put(U32.to_nat(d), Tree.reify(U32, Packed.alloc(len)), U32.sub(d, 1), len), Tree.reify(U32, prefix(len, d)),
    Dec.put.actual(U32.to_nat(d), Packed.alloc(len), U32.sub(d, 1), len)) :
    {Bytes.poke(Tar.put.str(" path=", _, d), U32.sub(len, 1), 10) == Tree.reify(U32, shell(len, d)) : Array<U32>}
  %Equal.sym(Array<U32>, Tar.put.str(" path=", Tree.reify(U32, prefix(len, d)), d), Tree.reify(U32, text(len, d)), H.write.text(" path=", prefix(len, d), d)) :
    {Bytes.poke(_, U32.sub(len, 1), 10) == Tree.reify(U32, shell(len, d)) : Array<U32>}
  %Hub.poke(text(len, d), U32.sub(len, 1), 10) : {_ == Tree.reify(U32, shell(len, d)) : Array<U32>}
  {==}

def record_at(+nl: U32, +len: U32, +d: U32, +src: Tree.Tree<U32>) ->
    {Tar.rec.fin(len, Bytes.copy(nl, Tree.reify(U32, src),
      Bytes.poke(Tar.put.str(" path=", Tar.dec.put(U32.to_nat(d), Bytes.alloc(len), U32.sub(d, 1), len), d), U32.sub(len, 1), 10),
      0, U32.add(d, 6))) == (Tree.reify(U32, src), Bytes.Bytes{len, Tree.reify(U32, tree(nl, len, d, src))}) : Array<U32> & Bytes.Bytes}:
  +o = shell(len, d)
  %Equal.sym(Array<U32>, Bytes.poke(Tar.put.str(" path=", Tar.dec.put(U32.to_nat(d), Bytes.alloc(len), U32.sub(d, 1), len), d), U32.sub(len, 1), 10),
    Tree.reify(U32, o), shell.native(len, d)) :
    {Tar.rec.fin(len, Bytes.copy(nl, Tree.reify(U32, src), _, 0, U32.add(d, 6))) ==
      (Tree.reify(U32, src), Bytes.Bytes{len, Tree.reify(U32, tree(nl, len, d, src))}) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(nl, Tree.reify(U32, src), Tree.reify(U32, o), 0, U32.add(d, 6)),
    (Tree.reify(U32, src), Tree.reify(U32, tree(nl, len, d, src))), Hub.copy_bridge(nl, src, o, 0, U32.add(d, 6))) :
    {Tar.rec.fin(len, _) == (Tree.reify(U32, src), Bytes.Bytes{len, Tree.reify(U32, tree(nl, len, d, src))}) : Array<U32> & Bytes.Bytes}
  {==}

def record(+nl: U32, +src: Tree.Tree<U32>) ->
    {Tar.pr.record(Tree.reify(U32, src), nl) ==
      (Tree.reify(U32, src), Bytes.Bytes{Tar.rec.len(nl), Tree.reify(U32, tree(nl, Tar.rec.len(nl), Tar.digits(Tar.rec.len(nl)), src))}) : Array<U32> & Bytes.Bytes}:
  +len = Tar.rec.len(nl)
  record_at(nl, len, Tar.digits(len), src)
