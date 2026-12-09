import Base
import ./http2.bend as H
import ./frame-buf.bend as Buf
import ./frame-encode-copy.bend as Copy
import ./frame-encode-refine.bend as Refine
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def checked(+max: U32, +kind: U32, +flags: U32, +id: U32, b: Bytes.Bytes,
    valid: {H.inspect(max, kind, flags, id, b) == H.Valid{H.Frame{kind, flags, id, b}} : H.Checked},
    allowed: {U32.is_eq(U32.and(flags, U32.not(H.allowed(kind))), 0) == True{} : Bool}) ->
    {H.encode(max, H.Frame{kind, flags, id, b}) == H.encode.flags(True{}, kind, flags, id, b) : Result<&1, &1, H.Error, Bytes.Bytes>}:
  %Equal.sym(H.Checked, H.inspect(max, kind, flags, id, b), H.Valid{H.Frame{kind, flags, id, b}}, valid) :
    {H.encode.checked(_) == H.encode.flags(True{}, kind, flags, id, b) : Result<&1, &1, H.Error, Bytes.Bytes>}
  %Equal.sym(Bool, U32.is_eq(U32.and(flags, U32.not(H.allowed(kind))), 0), True{}, allowed) :
    {H.encode.flags(_, kind, flags, id, b) == H.encode.flags(True{}, kind, flags, id, b) : Result<&1, &1, H.Error, Bytes.Bytes>}
  {==}

def encode(+max: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +src: Tree.Tree<U32>,
    valid: {H.inspect(max, kind, flags, id, Bytes.Bytes{len, Tree.reify(U32, src)}) ==
      H.Valid{H.Frame{kind, flags, id, Bytes.Bytes{len, Tree.reify(U32, src)}}} : H.Checked},
    allowed: {U32.is_eq(U32.and(flags, U32.not(H.allowed(kind))), 0) == True{} : Bool},
    room: MNat.le(9n, U32.to_nat(U32.add(len, 9)))) ->
    {H.encode(max, H.Frame{kind, flags, id, Bytes.Bytes{len, Tree.reify(U32, src)}}) ==
      Copy.result(len, src, Buf.t9(U32.add(len, 9), len, kind, flags, id)) : Result<&1, &1, H.Error, Bytes.Bytes>}:
  %Equal.sym(Result<&1, &1, H.Error, Bytes.Bytes>, H.encode(max, H.Frame{kind, flags, id, Bytes.Bytes{len, Tree.reify(U32, src)}}),
      H.encode.flags(True{}, kind, flags, id, Bytes.Bytes{len, Tree.reify(U32, src)}),
      checked(max, kind, flags, id, Bytes.Bytes{len, Tree.reify(U32, src)}, valid, allowed)) :
    {_ == Copy.result(len, src, Buf.t9(U32.add(len, 9), len, kind, flags, id)) : Result<&1, &1, H.Error, Bytes.Bytes>}
  Refine.flags(len, kind, flags, id, src, room)
