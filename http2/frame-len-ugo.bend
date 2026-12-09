import Base
import ../bytes/b64rt-proof.bend as PackedRead
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ./frame-len-read.bend as Read

def ugo3(+t: Tree.Tree<U32>) ->
    {PackedRead.ugo(3n, t, 0, True{}, 0, Packed.peek(t, 0)) ==
      Read.join3(U32.or(0, Packed.peek(t, 0)), Packed.peek(t, 1), Packed.peek(t, 2)) : U32}:
  {==}

def read3(+t: Tree.Tree<U32>) ->
    {PackedRead.ugo(3n, t, 0, True{}, 0, Packed.peek(t, 0)) ==
      Read.join3(Packed.peek(t, 0), Packed.peek(t, 1), Packed.peek(t, 2)) : U32}:
  %Field.u32_zero_or(Packed.peek(t, 0)) :
    {PackedRead.ugo(3n, t, 0, True{}, 0, Packed.peek(t, 0)) == Read.join3(_, Packed.peek(t, 1), Packed.peek(t, 2)) : U32}
  ugo3(t)
