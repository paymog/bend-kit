import Base
import ./http2.bend as H
import ./frame-buf.bend as Buf
import ./frame-buf-eq.bend as Trees
import ./frame-encode-flags.bend as Write
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def header(+len: U32, +kind: U32, +flags: U32, +id: U32, room: MNat.le(9n, U32.to_nat(U32.add(len, 9)))) ->
    {H.encode.header(len, kind, flags, id) == Buf.header(U32.add(len, 9), len, kind, flags, id) : Bytes.Bytes}:
  +n = U32.add(len, 9)
  %Equal.sym(Tree.Tree<U32>, Buf.t9(n, len, kind, flags, id), Write.header_tree(n, len, kind, flags, id), Trees.t9_eq(n, len, kind, flags, id)) :
    {H.encode.header(len, kind, flags, id) == Bytes.Bytes{n, Tree.reify(U32, _)} : Bytes.Bytes}
  Write.header(n, len, kind, flags, id, room)
