import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/copy-model.bend as Copy
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as Slice
import ../bytes/reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def copied(+m: U32, +total: U32, +left: U32, +body: Tree.Tree<U32>, +src: Tree.Tree<U32>) -> Tree.Tree<U32>:
  Packed.copy(m, src, body, 0, U32.sub(total, left))

def put_tree(+m: U32, +total: U32, +left: U32, +body: Tree.Tree<U32>, +len: U32, +src: Tree.Tree<U32>) ->
    {Http.rl.put(m, left, Head.Buf(total, body), Head.Buf(len, src)) ==
      (Head.Buf(total, copied(m, total, left, body, src)), Head.Buf(len, src)) : Bytes.Bytes & Bytes.Bytes}:
  +next = copied(m, total, left, body, src)
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(m, Tree.reify(U32, src), Tree.reify(U32, body), 0, U32.sub(total, left)),
      (Tree.reify(U32, src), Tree.reify(U32, next)), Hub.copy_bridge(m, src, body, 0, U32.sub(total, left))) :
    {Http.rl.put.of(total, len, _) == (Head.Buf(total, copied(m, total, left, body, src)), Head.Buf(len, src)) : Bytes.Bytes & Bytes.Bytes}
  {==}

def span_in(+start: U32, +m: U32, +len: U32, +limit: Nat, within: MNat.le(Nat.add(U32.to_nat(start), U32.to_nat(m)), U32.to_nat(len)),
    size: Head.Bounded(len, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    MNat.le(Nat.add(U32.to_nat(start), U32.to_nat(m)), Nat.mul(Lemmas.pow2(Local.depth(Local.words(len))), 4n)):
  MNat.le_trans(Nat.add(U32.to_nat(start), U32.to_nat(m)), U32.to_nat(len), Nat.mul(Lemmas.pow2(Local.depth(Local.words(len))), 4n),
    within, Reverse.cap_of(len, limit, size, fits))

def span_bound(+start: U32, +m: U32, +len: U32, +limit: Nat, within: MNat.le(Nat.add(U32.to_nat(start), U32.to_nat(m)), U32.to_nat(len)),
    size: Head.Bounded(len, limit)) -> MNat.lt(Nat.add(U32.to_nat(start), U32.to_nat(m)), limit):
  +n = U32.to_nat(len)
  MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(start), U32.to_nat(m)), Nat.add(n, 3n), limit,
    MNat.le_trans(Nat.add(U32.to_nat(start), U32.to_nat(m)), n, Nat.add(n, 3n), within, MNat.le_add_right(n, 3n)), size)

def take_source(+m: U32, +len: U32, +src: Tree.Tree<U32>, inside: MNat.le(U32.to_nat(m), U32.to_nat(len))) ->
    {Model.take_s(U32.to_nat(m), Model.bytes_of(src)) == Model.take_s(U32.to_nat(m), Model.take_s(U32.to_nat(len), Model.bytes_of(src))) : String}:
  Equal.sym(String, Model.take_s(U32.to_nat(m), Model.take_s(U32.to_nat(len), Model.bytes_of(src))),
    Model.take_s(U32.to_nat(m), Model.bytes_of(src)), Slice.take_take(U32.to_nat(m), U32.to_nat(len), Model.bytes_of(src), inside))

def put_bytes(+m: U32, +total: U32, +left: U32, +body: Tree.Tree<U32>, +len: U32, +src: Tree.Tree<U32>, +limit: Nat,
    cb: Head.Canon(total, body), cs: Head.Canon(len, src), +bsize: Head.Bounded(total, limit), +ssize: Head.Bounded(len, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +in_src: MNat.le(U32.to_nat(m), U32.to_nat(len)),
    +in_dst: MNat.le(Nat.add(U32.to_nat(U32.sub(total, left)), U32.to_nat(m)), U32.to_nat(total))) ->
    {Model.bytes_of(copied(m, total, left, body, src)) == Copy.over(Model.bytes_of(body), U32.to_nat(U32.sub(total, left)),
      Model.take_s(U32.to_nat(m), Model.take_s(U32.to_nat(len), Model.bytes_of(src)))) : String}:
  +ds = Local.depth(Local.words(len))
  +dd = Local.depth(Local.words(total))
  +at = U32.sub(total, left)
  +s = Model.bytes_of(src)
  +d = Model.bytes_of(body)
  +k = U32.to_nat(m)
  +j = U32.to_nat(at)
  +lhs = Model.bytes_of(copied(m, total, left, body, src))
  +right = Copy.over(d, j, Model.take_s(k, s))
  +h = Copy.copy_model(m, ds, dd, src, body, 0, at,
    Reverse.shape_of_canon(ds, src, len, Head.canonical_shape(len, src, cs)),
    Reverse.shape_of_canon(dd, body, total, Head.canonical_shape(total, body, cb)),
    Reverse.depth_of(len, limit, ssize, fits), Reverse.depth_of(total, limit, bsize, fits),
    span_in(0, m, len, limit, in_src, ssize, fits), span_in(at, m, total, limit, in_dst, bsize, fits),
    limit, fits, span_bound(0, m, len, limit, in_src, ssize), span_bound(at, m, total, limit, in_dst, bsize))
  %Equal.sym(String, lhs, right, h) : {_ == Copy.over(d, j, Model.take_s(k, Model.take_s(U32.to_nat(len), s))) : String}
  Equal.cong(String, String, p => Copy.over(d, j, p), Model.take_s(k, s), Model.take_s(k, Model.take_s(U32.to_nat(len), s)), take_source(m, len, src, in_src))
