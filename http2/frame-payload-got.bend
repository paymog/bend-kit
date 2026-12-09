# A parsed payload whose check succeeds is the frame, and the unread slice is the remainder.
import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./http2.bend as H
import ./frame-consume-proof.bend as Use
import ./frame-header-proof.bend as Head
import ./frame-window-proof.bend as Window
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as MNat

def got(+max: U32, +len: U32, +kind: U32, +flags: U32, +stream: U32, +n: U32, +t: Tree.Tree<U32>,
    h: MNat.le(9n+U32.to_nat(len), U32.to_nat(n)), f: H.Frame, rest: Bytes.Bytes,
    saw: {H.inspect(max, kind, flags, stream, Window.part(n, t, 9, len)) == H.Valid{f} : H.Checked},
    tail: {Window.suffix(n, t, U32.add(len, 9)) == rest : Bytes.Bytes}) ->
    {H.parse.payload(max, len, kind, flags, stream, Head.buf(n, t)) == H.Got{f, rest} : H.Decode}:
  %Equal.sym(H.Decode, H.parse.payload(max, len, kind, flags, stream, Head.buf(n, t)),
      Use.finish(H.inspect(max, kind, flags, stream, Window.part(n, t, 9, len)), Window.suffix(n, t, U32.add(len, 9))),
      Use.consume(max, len, kind, flags, stream, n, t, h)) :
    {_ == H.Got{f, rest} : H.Decode}
  %Equal.sym(H.Checked, H.inspect(max, kind, flags, stream, Window.part(n, t, 9, len)), H.Valid{f}, saw) :
    {Use.finish(_, Window.suffix(n, t, U32.add(len, 9))) == H.Got{f, rest} : H.Decode}
  %Equal.sym(Bytes.Bytes, Window.suffix(n, t, U32.add(len, 9)), rest, tail) :
    {Use.finish(H.Valid{f}, _) == H.Got{f, rest} : H.Decode}
  {==}
