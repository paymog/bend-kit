# Bytes.copy at offset 9 is the tree copy. No header-write import.
import Base
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def copied(+len: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>) ->
    {Bytes.copy(len, Tree.reify(U32, src), Tree.reify(U32, dst), 0, 9) ==
      (Tree.reify(U32, src), Tree.reify(U32, Packed.copy(len, src, dst, 0, 9))) : Array<U32> & Array<U32>}:
  Hub.copy_bridge(len, src, dst, 0, 9)
