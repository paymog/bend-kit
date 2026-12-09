# A header whose first three bytes are a length's big-endian form reads that length back.
import Base
import ../bytes/b64rt-proof.bend as PackedRead
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ./frame-header-proof.bend as Head
import ./frame-len-ugo.bend as Ugo
import ./frame-len-read.bend as Read
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def header_len(+t: Tree.Tree<U32>, +len: U32,
    e0: {Packed.peek(t, 0) == Bytes.b8(U32.shrn(len, 16n)) : U32},
    e1: {Packed.peek(t, 1) == Bytes.b8(U32.shrn(len, 8n)) : U32},
    e2: {Packed.peek(t, 2) == Bytes.b8(len) : U32},
    z: {U32.shrn(len, 24n) == 0 : U32}) ->
    {Head.read(t, 0, 3) == len : U32}:
  %Equal.sym(U32, PackedRead.ugo(3n, t, 0, True{}, 0, Packed.peek(t, 0)), Read.join3(Packed.peek(t, 0), Packed.peek(t, 1), Packed.peek(t, 2)), Ugo.read3(t)) : {_ == len : U32}
  %Equal.sym(U32, Packed.peek(t, 0), Bytes.b8(U32.shrn(len, 16n)), e0) :
    {Read.join3(_, Packed.peek(t, 1), Packed.peek(t, 2)) == len : U32}
  %Equal.sym(U32, Packed.peek(t, 1), Bytes.b8(U32.shrn(len, 8n)), e1) :
    {Read.join3(Bytes.b8(U32.shrn(len, 16n)), _, Packed.peek(t, 2)) == len : U32}
  %Equal.sym(U32, Packed.peek(t, 2), Bytes.b8(len), e2) :
    {Read.join3(Bytes.b8(U32.shrn(len, 16n)), Bytes.b8(U32.shrn(len, 8n)), _) == len : U32}
  Read.len_back(len, z)
