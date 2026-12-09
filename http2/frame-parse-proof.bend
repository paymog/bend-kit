import Base
import ./http2.bend as H
import ./frame-header-proof.bend as Header
import ./frame-bytes-proof.bend as Wire
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def dispatch(+max: U32, +s: String, b: Bytes.Bytes) -> H.Decode:
  Header.header_dispatch(max, Wire.scan(3n, s, 0n, 0), Model.byte_at(s, 3n), Model.byte_at(s, 4n), Wire.scan(4n, s, 5n, 0), b)

def header(+max: U32, +n: U32, +t: Tree.Tree<U32>, +lim: Nat, +c: Wire.Canon(n, t), +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {H.parse(max, Header.buf(n, t)) == dispatch(max, Wire.text(n, t), Header.buf(n, t)) : H.Decode}:
  +s = Wire.text(n, t)
  +l = Header.read(t, 0, 3)
  +k = Packed.peek(t, 3)
  +f = Packed.peek(t, 4)
  +id = Header.read(t, 5, 4)
  -src = Header.buf(n, t)
  -out = dispatch(max, s, src)
  +room3 = MNat.le_trans(3n, 9n, U32.to_nat(n), {==}, room)
  +byte3 = MNat.lt_of_lt_of_le(3n, 9n, U32.to_nat(n), {==}, room)
  +byte4 = MNat.lt_of_lt_of_le(4n, 9n, U32.to_nat(n), {==}, room)
  %Equal.sym(H.Decode, H.parse(max, src), Header.header_dispatch(max, l, k, f, id, src), Header.full_header(max, n, t, room)) :
    {_ == out : H.Decode}
  %Equal.sym(U32, l, Wire.scan(3n, s, 0n, 0), Wire.scan_tree(3n, n, t, 0, 0, lim, c, b, h, room3)) :
    {Header.header_dispatch(max, _, k, f, id, src) == out : H.Decode}
  %Equal.sym(U32, k, Model.byte_at(s, 3n), Wire.octet(n, t, 3, lim, c, b, h, byte3)) :
    {Header.header_dispatch(max, Wire.scan(3n, s, 0n, 0), _, f, id, src) == out : H.Decode}
  %Equal.sym(U32, f, Model.byte_at(s, 4n), Wire.octet(n, t, 4, lim, c, b, h, byte4)) :
    {Header.header_dispatch(max, Wire.scan(3n, s, 0n, 0), Model.byte_at(s, 3n), _, id, src) == out : H.Decode}
  Equal.cong(U32, H.Decode, x => Header.header_dispatch(max, Wire.scan(3n, s, 0n, 0), Model.byte_at(s, 3n), Model.byte_at(s, 4n), x, Header.buf(n, t)),
    id, Wire.scan(4n, s, 5n, 0), Wire.scan_tree(4n, n, t, 5, 0, lim, c, b, h, room))

def dispatch_prefix(+max: U32, +s: String, +r: String, -b: Bytes.Bytes, +room: MNat.le(9n, String.length(s))) ->
    {dispatch(max, s ++ r, b) == dispatch(max, s, b) : H.Decode}:
  +n = String.length(s)
  +l = Wire.scan(3n, s, 0n, 0)
  +k = Model.byte_at(s, 3n)
  +f = Model.byte_at(s, 4n)
  +id = Wire.scan(4n, s, 5n, 0)
  -out = Header.header_dispatch(max, l, k, f, id, b)
  %Equal.sym(U32, Wire.scan(3n, s ++ r, 0n, 0), l, Wire.scan_prefix(3n, s, r, 0n, 0, MNat.le_trans(3n, 9n, n, {==}, room))) :
    {Header.header_dispatch(max, _, Model.byte_at(s ++ r, 3n), Model.byte_at(s ++ r, 4n), Wire.scan(4n, s ++ r, 5n, 0), b) == out : H.Decode}
  %Equal.sym(U32, Model.byte_at(s ++ r, 3n), k, Model.byte_at_left(s, r, 3n, MNat.lt_of_lt_of_le(3n, 9n, n, {==}, room))) :
    {Header.header_dispatch(max, l, _, Model.byte_at(s ++ r, 4n), Wire.scan(4n, s ++ r, 5n, 0), b) == out : H.Decode}
  %Equal.sym(U32, Model.byte_at(s ++ r, 4n), f, Model.byte_at_left(s, r, 4n, MNat.lt_of_lt_of_le(4n, 9n, n, {==}, room))) :
    {Header.header_dispatch(max, l, k, _, Wire.scan(4n, s ++ r, 5n, 0), b) == out : H.Decode}
  %Equal.sym(U32, Wire.scan(4n, s ++ r, 5n, 0), id, Wire.scan_prefix(4n, s, r, 5n, 0, room)) :
    {Header.header_dispatch(max, l, k, f, _, b) == out : H.Decode}
  {==}
