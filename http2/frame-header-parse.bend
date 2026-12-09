# A written header parses back to its length, kind, flags, and stream.
# The read-back proofs are passed in: calling them here overflowed the checker
# (bendlang/bend#1071).
import Base
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ./http2.bend as H
import ./frame-header-proof.bend as Head
import bend-mathlib@0.8.0.0/nat.bend as MNat

def parsed(+max: U32, +n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +t: Tree.Tree<U32>,
    +room: MNat.le(9n, U32.to_nat(n)),
    len_eq: {Head.read(t, 0, 3) == len : U32},
    kind_eq: {Packed.peek(t, 3) == kind : U32},
    flags_eq: {Packed.peek(t, 4) == flags : U32},
    id_eq: {Head.read(t, 5, 4) == id : U32}) ->
    {H.parse(max, Head.buf(n, t)) == Head.header_dispatch(max, len, kind, flags, id, Head.buf(n, t)) : H.Decode}:
  %len_eq : {H.parse(max, Head.buf(n, t)) == Head.header_dispatch(max, _, kind, flags, id, Head.buf(n, t)) : H.Decode}
  %kind_eq : {H.parse(max, Head.buf(n, t)) == Head.header_dispatch(max, Head.read(t, 0, 3), _, flags, id, Head.buf(n, t)) : H.Decode}
  %flags_eq : {H.parse(max, Head.buf(n, t)) == Head.header_dispatch(max, Head.read(t, 0, 3), Packed.peek(t, 3), _, id, Head.buf(n, t)) : H.Decode}
  %id_eq : {H.parse(max, Head.buf(n, t)) == Head.header_dispatch(max, Head.read(t, 0, 3), Packed.peek(t, 3), Packed.peek(t, 4), _, Head.buf(n, t)) : H.Decode}
  Head.full_header(max, n, t, room)
