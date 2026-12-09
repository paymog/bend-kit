import Base
import ./http2.bend as H
import ./frame-buf.bend as Buf
import ./frame-encode-header.bend as Header
import ./frame-encode-copy.bend as Copy
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def flags(+len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>, room: MNat.le(9n, U32.to_nat(U32.add(len, 9)))) ->
    {H.encode.flags(True{}, kind, flags, id, Bytes.Bytes{len, Tree.reify(U32, src)}) ==
      Copy.result(len, src, Buf.t9(U32.add(len, 9), len, kind, flags, id)) : Result<&1, &1, H.Error, Bytes.Bytes>}:
  Copy.flags(len, kind, flags, id, src, Buf.t9(U32.add(len, 9), len, kind, flags, id), Header.header(len, kind, flags, id, room))
