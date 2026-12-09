import Base
import ./http2.bend as H
import ./frame-consume-proof.bend as Consume
import ./frame-header-proof.bend as Head
import ./frame-payload-got.bend as Got
import ./frame-size-step.bend as Size
import ./frame-suffix-zero.bend as End
import ./frame-window-proof.bend as Window
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def got(+max: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +t: Tree.Tree<U32>, b: Bytes.Bytes,
    inside: MNat.le(9n+U32.to_nat(len), U32.to_nat(U32.add(len, 9))),
    valid: {H.inspect(max, kind, flags, id, b) == H.Valid{H.Frame{kind, flags, id, b}} : H.Checked},
    payload: {Window.part(U32.add(len, 9), t, 9, len) == b : Bytes.Bytes}) ->
    {H.parse.payload(max, len, kind, flags, id, Head.buf(U32.add(len, 9), t)) == H.Got{H.Frame{kind, flags, id, b}, Bytes.new(0)} : H.Decode}:
  +n = U32.add(len, 9)
  saw : {H.inspect(max, kind, flags, id, Window.part(n, t, 9, len)) == H.Valid{H.Frame{kind, flags, id, b}} : H.Checked} =
    (%Equal.sym(Bytes.Bytes, Window.part(n, t, 9, len), b, payload) : {H.inspect(max, kind, flags, id, _) == H.Valid{H.Frame{kind, flags, id, b}} : H.Checked}; valid)
  Got.got(max, len, kind, flags, id, n, t, inside, H.Frame{kind, flags, id, b}, Bytes.new(0), saw, End.empty(n, t))

def read(+max: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +n: U32, +t: Tree.Tree<U32>,
    room: MNat.le(9n, U32.to_nat(n)), inside: MNat.le(9n+U32.to_nat(len), U32.to_nat(n)),
    small: {U32.is_gt(len, max) == False{} : Bool}, unmasked: {U32.and(id, 2147483647) == id : U32},
    header: {H.parse(max, Head.buf(n, t)) == Head.header_dispatch(max, len, kind, flags, id, Head.buf(n, t)) : H.Decode}) ->
    {H.parse(max, Head.buf(n, t)) == H.parse.payload(max, len, kind, flags, id, Head.buf(n, t)) : H.Decode}:
  %Equal.sym(H.Decode, H.parse(max, Head.buf(n, t)), Head.header_dispatch(max, len, kind, flags, id, Head.buf(n, t)), header) :
    {_ == H.parse.payload(max, len, kind, flags, id, Head.buf(n, t)) : H.Decode}
  enough : {U32.is_le(len, U32.sub(n, 9)) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(len, U32.sub(n, 9)), Nat.is_le(9n+U32.to_nat(len), U32.to_nat(n)), Consume.enough(n, len, room)) : {_ == True{} : Bool}; inside)
  Size.ready(max, len, kind, flags, id, n, Tree.reify(U32, t), unmasked, small, enough)
