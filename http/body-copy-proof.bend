import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/copy-model.bend as Copy
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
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

def after_write(+b: String, +a: Nat, +l: String, +tail: Nat, +fit: MNat.le(a, String.length(b))) ->
    {Lane.drop_s(Nat.add(Nat.add(a, String.length(l)), tail), Copy.over(b, a, l)) ==
      Lane.drop_s(Nat.add(Nat.add(a, String.length(l)), tail), b) : String}:
  +p = Model.take_s(a, b)
  +end = Nat.add(a, String.length(l))
  +r = Lane.drop_s(end, b)
  +length : {String.length(p ++ l) == end : Nat} = (
    %Equal.sym(Nat, String.length(p ++ l), Nat.add(String.length(p), String.length(l)), Packed.length_append(p, l)) :
      {_ == end : Nat}
    Equal.cong(Nat, Nat, n => Nat.add(n, String.length(l)), String.length(p), a, Model.length_take(a, b, fit)))
  %Equal.sym(String, p ++ (l ++ r), (p ++ l) ++ r, Equal.sym(String, (p ++ l) ++ r, p ++ (l ++ r), Packed.append_assoc(p, l, r))) :
    {Lane.drop_s(Nat.add(end, tail), _) == Lane.drop_s(Nat.add(end, tail), b) : String}
  %Equal.sym(Nat, end, String.length(p ++ l), Equal.sym(Nat, String.length(p ++ l), end, length)) :
    {Lane.drop_s(Nat.add(_, tail), (p ++ l) ++ r) == Lane.drop_s(Nat.add(end, tail), b) : String}
  Equal.trans(String, Lane.drop_s(Nat.add(String.length(p ++ l), tail), (p ++ l) ++ r), Lane.drop_s(tail, r),
    Lane.drop_s(Nat.add(end, tail), b), Copy.drop_len_add(p ++ l, tail, r),
    Equal.sym(String, Lane.drop_s(Nat.add(end, tail), b), Lane.drop_s(tail, r), Pad.drop_add(end, tail, b)))

def padding_same(+b: String, +a: Nat, +l: String, +n: Nat, +start: MNat.le(a, String.length(b)),
    within: MNat.le(Nat.add(a, String.length(l)), n)) ->
    {Lane.drop_s(n, Copy.over(b, a, l)) == Lane.drop_s(n, b) : String}:
  +end = Nat.add(a, String.length(l))
  %MNat.add_sub_of_le(end, n, within) :
    {Lane.drop_s(_, Copy.over(b, a, l)) == Lane.drop_s(_, b) : String}
  after_write(b, a, l, Nat.sub(n, end), start)

def put_canonical(+m: U32, +total: U32, +left: U32, +body: Tree.Tree<U32>, +len: U32, +src: Tree.Tree<U32>, +limit: Nat,
    +cb: Head.Canon(total, body), +cs: Head.Canon(len, src), +bsize: Head.Bounded(total, limit), +ssize: Head.Bounded(len, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +in_src: MNat.le(U32.to_nat(m), U32.to_nat(len)),
    +in_dst: MNat.le(Nat.add(U32.to_nat(U32.sub(total, left)), U32.to_nat(m)), U32.to_nat(total))) ->
    Head.Canon(total, copied(m, total, left, body, src)):
  +at = U32.sub(total, left)
  +a = U32.to_nat(at)
  +n = U32.to_nat(total)
  +k = U32.to_nat(m)
  +l = U32.to_nat(len)
  +ds = Local.depth(Local.words(len))
  +dd = Local.depth(Local.words(total))
  +shape = Head.canonical_shape(total, body, cb)
  sh = Reverse.shape_of_canon(dd, body, total, shape)
  +dst = Model.bytes_of(body)
  +src_text = Model.take_s(l, Model.bytes_of(src))
  +piece = Model.take_s(k, src_text)
  +nfit : MNat.le(n, String.length(dst)) = (
    %Equal.sym(Nat, String.length(dst), Nat.mul(Lemmas.pow2(dd), 4n), Model.len_bytes(dd, body, Reverse.shape_of_canon(dd, body, total, shape))) : MNat.le(n, _)
    Reverse.cap_of(total, limit, bsize, fits))
  +start : MNat.le(a, String.length(dst)) =
    MNat.le_trans(a, n, String.length(dst), MNat.le_trans(a, Nat.add(a, k), n, MNat.le_add_right(a, k), in_dst), nfit)
  +source_fit : MNat.le(l, String.length(Model.bytes_of(src))) = (
    %Equal.sym(Nat, String.length(Model.bytes_of(src)), Nat.mul(Lemmas.pow2(ds), 4n),
      Model.len_bytes(ds, src, Reverse.shape_of_canon(ds, src, len, Head.canonical_shape(len, src, cs)))) : MNat.le(l, _)
    Reverse.cap_of(len, limit, ssize, fits))
  +length : {String.length(piece) == k : Nat} =
    Model.length_take(k, src_text, (%Equal.sym(Nat, String.length(src_text), l, Model.length_take(l, Model.bytes_of(src), source_fit)) : MNat.le(k, _); in_src))
  +end : MNat.le(Nat.add(a, String.length(piece)), n) = (%Equal.sym(Nat, String.length(piece), k, length) : MNat.le(Nat.add(a, _), n); in_dst)
  z : Lane.Zero(Lane.drop_s(n, Model.bytes_of(copied(m, total, left, body, src)))) = (
    %Equal.sym(String, Model.bytes_of(copied(m, total, left, body, src)), Copy.over(dst, a, piece),
      put_bytes(m, total, left, body, len, src, limit, cb, cs, bsize, ssize, fits, in_src, in_dst)) : Lane.Zero(Lane.drop_s(n, _))
    %Equal.sym(String, Lane.drop_s(n, Copy.over(dst, a, piece)), Lane.drop_s(n, dst), padding_same(dst, a, piece, n, start, end)) : Lane.Zero(_)
    Model.canon_zero(dd, body, total, U32.is_lt(total, Model.half_u(dd)), {==},
      Model.triple(dd, body, Reverse.shape_of_canon(dd, body, total, shape)), Reverse.depth_of(total, limit, bsize, fits), shape))
  Reverse.canonical_tree(total, copied(m, total, left, body, src), limit, bsize, fits, Packed.copy_shape(dd, m, src, body, 0, at, sh), z)
