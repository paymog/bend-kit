# Join a header-write equation and a copy equation into encode.flags.
# The two proofs stay in other files; checking them together exceeded 20 GB.
import Base
import ./http2.bend as H
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def encoded(+len: U32, +kind: U32, +flags: U32, +id: U32, +data: Tree.Tree<U32>, +header: Tree.Tree<U32>,
    wrote: {Bytes.set.u32be(Bytes.set(Bytes.set(Bytes.put(Bytes.new(U32.add(len, 9)), 0, 3, True{}, len), 3, kind), 4, flags), 5, id) ==
      Head.buf(U32.add(len, 9), header) : Bytes.Bytes},
    copied: {Bytes.copy(len, Tree.reify(U32, data), Tree.reify(U32, header), 0, 9) ==
      (Tree.reify(U32, data), Tree.reify(U32, Packed.copy(len, data, header, 0, 9))) : Array<U32> & Array<U32>}) ->
    {H.encode.flags(True{}, kind, flags, id, Head.buf(len, data)) ==
      Done{Head.buf(U32.add(len, 9), Packed.copy(len, data, header, 0, 9))} : Result<&1, &1, H.Error, Bytes.Bytes>}:
  +n = U32.add(len, 9)
  -arr = Tree.reify(U32, data)
  -out : Result<&1, &1, H.Error, Bytes.Bytes> = Done{Head.buf(n, Packed.copy(len, data, header, 0, 9))}
  %Equal.sym(Bytes.Bytes,
    Bytes.set.u32be(Bytes.set(Bytes.set(Bytes.put(Bytes.new(n), 0, 3, True{}, len), 3, kind), 4, flags), 5, id),
    Head.buf(n, header), wrote) :
    {H.encode.buffer(_, arr, len) == out : Result<&1, &1, H.Error, Bytes.Bytes>}
  %Equal.sym(Array<U32> & Array<U32>,
    Bytes.copy(len, Tree.reify(U32, data), Tree.reify(U32, header), 0, 9),
    (Tree.reify(U32, data), Tree.reify(U32, Packed.copy(len, data, header, 0, 9))), copied) :
    {Done{Bytes.Bytes{n, Bytes.dst(_)}} == out : Result<&1, &1, H.Error, Bytes.Bytes>}
  {==}
