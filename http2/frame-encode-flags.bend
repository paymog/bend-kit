# encode.flags writes the header then copies the payload. Not frame-write-proof.
import Base
import ./http2.bend as H
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/put-proof.bend as Put
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def put(+n: U32, +t: Tree.Tree<U32>, +i: U32, +w: U32, +v: U32, room: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), U32.to_nat(n))) ->
    {Bytes.put(Head.buf(n, t), i, w, True{}, v) == Head.buf(n, Put.put_t(True{}, t, i, w, True{}, v)) : Bytes.Bytes}:
  %Equal.sym(Bool, Bytes.fits(n, i, w), True{}, Head.fits(n, i, w, room)) :
    {Bytes.put.if(_, n, Tree.reify(U32, t), i, w, True{}, v) == Head.buf(n, Put.put_t(True{}, t, i, w, True{}, v)) : Bytes.Bytes}
  +j = U32.sub(U32.add(i, w), 1)
  Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{n, a}, Bytes.put.go(U32.to_nat(w), Tree.reify(U32, t), j, False{}, v),
    Tree.reify(U32, Put.put.go(U32.to_nat(w), t, j, False{}, v)), Equal.sym(Array<U32>, Tree.reify(U32, Put.put.go(U32.to_nat(w), t, j, False{}, v)),
      Bytes.put.go(U32.to_nat(w), Tree.reify(U32, t), j, False{}, v), Hub.put(U32.to_nat(w), t, j, False{}, v)))

def set(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, room: MNat.lt(U32.to_nat(i), U32.to_nat(n))) ->
    {Bytes.set(Head.buf(n, t), i, v) == Head.buf(n, Packed.poke(t, i, v)) : Bytes.Bytes}:
  %Equal.sym(Bool, U32.is_lt(i, n), True{}, Head.byte_fits(n, i, room)) :
    {Bytes.set.if(_, n, Tree.reify(U32, t), i, v) == Head.buf(n, Packed.poke(t, i, v)) : Bytes.Bytes}
  Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{n, a}, Bytes.poke(Tree.reify(U32, t), i, v), Tree.reify(U32, Packed.poke(t, i, v)),
    Equal.sym(Array<U32>, Tree.reify(U32, Packed.poke(t, i, v)), Bytes.poke(Tree.reify(U32, t), i, v), Hub.poke(t, i, v)))

def header_tree(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Tree.Tree<U32>:
  +t = Put.put.go(3n, Packed.alloc(n), 2, False{}, len)
  Put.put.go(4n, Packed.poke(Packed.poke(t, 3, kind), 4, flags), 8, False{}, id)

def header(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +room: MNat.le(9n, U32.to_nat(n))) ->
    {Bytes.set.u32be(Bytes.set(Bytes.set(Bytes.put(Bytes.new(n), 0, 3, True{}, len), 3, kind), 4, flags), 5, id) ==
      Head.buf(n, header_tree(n, len, kind, flags, id)) : Bytes.Bytes}:
  +fresh = Packed.alloc(n)
  +tmp = Put.put.go(3n, fresh, 2, False{}, len)
  +t3 = Packed.poke(tmp, 3, kind)
  +t4 = Packed.poke(t3, 4, flags)
  -out = Head.buf(n, header_tree(n, len, kind, flags, id))
  %Hub.alloc.model(n) :
    {Bytes.set.u32be(Bytes.set(Bytes.set(Bytes.put(Bytes.Bytes{n, _}, 0, 3, True{}, len), 3, kind), 4, flags), 5, id) == out : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.put(Head.buf(n, fresh), 0, 3, True{}, len), Head.buf(n, tmp), put(n, fresh, 0, 3, len, MNat.le_trans(3n, 9n, U32.to_nat(n), {==}, room))) :
    {Bytes.set.u32be(Bytes.set(Bytes.set(_, 3, kind), 4, flags), 5, id) == out : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.set(Head.buf(n, tmp), 3, kind), Head.buf(n, t3), set(n, tmp, 3, kind, MNat.lt_of_lt_of_le(3n, 9n, U32.to_nat(n), {==}, room))) :
    {Bytes.set.u32be(Bytes.set(_, 4, flags), 5, id) == out : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.set(Head.buf(n, t3), 4, flags), Head.buf(n, t4), set(n, t3, 4, flags, MNat.lt_of_lt_of_le(4n, 9n, U32.to_nat(n), {==}, room))) :
    {Bytes.set.u32be(_, 5, id) == out : Bytes.Bytes}
  put(n, t4, 5, 4, id, room)
