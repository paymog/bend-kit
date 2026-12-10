import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ./header-frame-proof.bend as F
import ./checksum-proof.bend as Sum
import ../bits/array-proof.bend as Bound
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def ids(+t: Tree.Tree<U32>, +mode: U32) -> Tree.Tree<U32>:
  H.oct(7n, H.oct(7n, H.oct(7n, t, 106, mode), 114, 0), 122, 0)

def ids.write(+t: Tree.Tree<U32>, +mode: U32) ->
  {Tar.oct.put(7n, Tar.oct.put(7n, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), 114, 0), 122, 0) == Tree.reify(U32, ids(t, mode)) : Array<U32>}:
  +m = H.oct(7n, t, 106, mode)
  +u = H.oct(7n, m, 114, 0)
  %Equal.sym(Array<U32>, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), Tree.reify(U32, m), H.write.oct(7n, t, 106, mode)) :
    {Tar.oct.put(7n, Tar.oct.put(7n, _, 114, 0), 122, 0) == Tree.reify(U32, ids(t, mode)) : Array<U32>}
  %Equal.sym(Array<U32>, Tar.oct.put(7n, Tree.reify(U32, m), 114, 0), Tree.reify(U32, u), H.write.oct(7n, m, 114, 0)) :
    {Tar.oct.put(7n, _, 122, 0) == Tree.reify(U32, ids(t, mode)) : Array<U32>}
  H.write.oct(7n, u, 122, 0)

def decorate(+t: Tree.Tree<U32>, +kind: U32) -> Tree.Tree<U32>:
  H.text("ustar\u{0}00", Packed.poke(H.text("        ", H.oct(11n, t, 146, 0), 148), 156, kind), 257)

def decorate.write(+t: Tree.Tree<U32>, +kind: U32) ->
  {Tar.put.str("ustar\u{0}00", Bytes.poke(Tar.put.str("        ", Tar.oct.put(11n, Tree.reify(U32, t), 146, 0), 148), 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}:
  +m = H.oct(11n, t, 146, 0)
  +s = H.text("        ", m, 148)
  +p = Packed.poke(s, 156, kind)
  %Equal.sym(Array<U32>, Tar.oct.put(11n, Tree.reify(U32, t), 146, 0), Tree.reify(U32, m), H.write.oct(11n, t, 146, 0)) :
    {Tar.put.str("ustar\u{0}00", Bytes.poke(Tar.put.str("        ", _, 148), 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}
  %Equal.sym(Array<U32>, Tar.put.str("        ", Tree.reify(U32, m), 148), Tree.reify(U32, s), H.write.text("        ", m, 148)) :
    {Tar.put.str("ustar\u{0}00", Bytes.poke(_, 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}
  %Hub.poke(s, 156, kind) : {Tar.put.str("ustar\u{0}00", _, 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}
  H.write.text("ustar\u{0}00", p, 257)

def fields(+t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32) -> Tree.Tree<U32>:
  decorate(H.oct(11n, ids(t, mode), 134, size), kind)

def fields.after.size(+t: Tree.Tree<U32>, +kind: U32, -a: Array<U32>, e: {a == Tree.reify(U32, t) : Array<U32>}) ->
  {Tar.put.str("ustar\u{0}00", Bytes.poke(Tar.put.str("        ", Tar.oct.put(11n, a, 146, 0), 148), 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}:
  %Equal.sym(Array<U32>, a, Tree.reify(U32, t), e) :
    {Tar.put.str("ustar\u{0}00", Bytes.poke(Tar.put.str("        ", Tar.oct.put(11n, _, 146, 0), 148), 156, kind), 257) == Tree.reify(U32, decorate(t, kind)) : Array<U32>}
  decorate.write(t, kind)

def fields.write(+t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32) ->
  {Tar.hdr.fields(mode, size, kind, Tree.reify(U32, t)) == Tree.reify(U32, fields(t, mode, size, kind)) : Array<U32>}:
  +a = ids(t, mode)
  +b = H.oct(11n, a, 134, size)
  fields.after.size(b, kind, Tar.oct.put(11n, Tar.oct.put(7n, Tar.oct.put(7n, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), 114, 0), 122, 0), 134, size),
    Equal.trans(Array<U32>, Tar.oct.put(11n, Tar.oct.put(7n, Tar.oct.put(7n, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), 114, 0), 122, 0), 134, size),
      Tar.oct.put(11n, Tree.reify(U32, a), 134, size), Tree.reify(U32, b),
      Equal.cong(Array<U32>, Array<U32>, r => Tar.oct.put(11n, r, 134, size),
        Tar.oct.put(7n, Tar.oct.put(7n, Tar.oct.put(7n, Tree.reify(U32, t), 106, mode), 114, 0), 122, 0), Tree.reify(U32, a), ids.write(t, mode)),
      H.write.oct(11n, a, 134, size)))

def ids.shape(+d: Nat, +t: Tree.Tree<U32>, +mode: U32, h: Bound.shape(d, Packed.as_bits(t))) -> Bound.shape(d, Packed.as_bits(ids(t, mode))):
  +a = H.oct(7n, t, 106, mode)
  +b = H.oct(7n, a, 114, 0)
  F.oct.shape(7n, d, b, 122, 0, F.oct.shape(7n, d, a, 114, 0, F.oct.shape(7n, d, t, 106, mode, h)))

def decorate.shape(+d: Nat, +t: Tree.Tree<U32>, +kind: U32, h: Bound.shape(d, Packed.as_bits(t))) -> Bound.shape(d, Packed.as_bits(decorate(t, kind))):
  +m = H.oct(11n, t, 146, 0)
  +s = H.text("        ", m, 148)
  +p = Packed.poke(s, 156, kind)
  F.text.shape("ustar\u{0}00", d, p, 257, F.put.shape(d, s, 156, kind, F.text.shape("        ", d, m, 148, F.oct.shape(11n, d, t, 146, 0, h))))

def fields.shape(+d: Nat, +t: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32, h: Bound.shape(d, Packed.as_bits(t))) -> Bound.shape(d, Packed.as_bits(fields(t, mode, size, kind))):
  +a = ids(t, mode)
  decorate.shape(d, H.oct(11n, a, 134, size), kind, F.oct.shape(11n, d, a, 134, size, ids.shape(d, t, mode, h)))
