import Base
import ./http2.bend as H
import ./frame-copy-bridge.bend as Bridge
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def result(+len: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>) -> Result<&1, &1, H.Error, Bytes.Bytes>:
  Done{Bytes.Bytes{U32.add(len, 9), Tree.reify(U32, Packed.copy(len, src, dst, 0, 9))}}

def copy(+len: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>) ->
    {H.encode.buffer(Bytes.Bytes{U32.add(len, 9), Tree.reify(U32, dst)}, Tree.reify(U32, src), len) == result(len, src, dst) : Result<&1, &1, H.Error, Bytes.Bytes>}:
  %Equal.sym(Array<U32> & Array<U32>,
    Bytes.copy(len, Tree.reify(U32, src), Tree.reify(U32, dst), 0, 9),
    (Tree.reify(U32, src), Tree.reify(U32, Packed.copy(len, src, dst, 0, 9))), Bridge.copied(len, src, dst)) :
    {Done{Bytes.Bytes{U32.add(len, 9), Bytes.dst(_)}} == result(len, src, dst) : Result<&1, &1, H.Error, Bytes.Bytes>}
  {==}

def flags(+len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>,
    header: {H.encode.header(len, kind, flags, id) ==
      Bytes.Bytes{U32.add(len, 9), Tree.reify(U32, dst)} : Bytes.Bytes}) ->
    {H.encode.flags(True{}, kind, flags, id, Bytes.Bytes{len, Tree.reify(U32, src)}) ==
      result(len, src, dst) : Result<&1, &1, H.Error, Bytes.Bytes>}:
  %Equal.sym(Bytes.Bytes, H.encode.header(len, kind, flags, id),
      Bytes.Bytes{U32.add(len, 9), Tree.reify(U32, dst)}, header) :
    {H.encode.buffer(_, Tree.reify(U32, src), len) == result(len, src, dst) : Result<&1, &1, H.Error, Bytes.Bytes>}
  copy(len, src, dst)
