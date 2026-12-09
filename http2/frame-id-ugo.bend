# The 4-byte stream reader is the join of header bytes 5-8.
import Base
import ../bytes/b64rt-proof.bend as PackedRead
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree

def join4(+a: U32, +b: U32, +c: U32, +d: U32) -> U32:
  U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), a), 8n), b), 8n), c), 8n), d)

def ugo4(+t: Tree.Tree<U32>) ->
    {PackedRead.ugo(4n, t, 5, True{}, 0, Packed.peek(t, 5)) ==
      join4(Packed.peek(t, 5), Packed.peek(t, 6), Packed.peek(t, 7), Packed.peek(t, 8)) : U32}:
  {==}
