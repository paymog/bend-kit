# Copying a payload at offset 9 lays its bytes over the header buffer.
import Base
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/copy-model.bend as Copy
import ../bytes/reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import ./frame-bytes-proof.bend as Wire
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def laid_tree(+m: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>) -> Tree.Tree<U32>:
  Packed.copy(m, src, dst, 0, 9)

def span_in(+start: U32, +m: U32, +len: U32, +limit: Nat, within: MNat.le(Nat.add(U32.to_nat(start), U32.to_nat(m)), U32.to_nat(len)),
    size: Wire.Bounded(len, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    MNat.le(Nat.add(U32.to_nat(start), U32.to_nat(m)), Nat.mul(Lemmas.pow2(Local.depth(Local.words(len))), 4n)):
  MNat.le_trans(Nat.add(U32.to_nat(start), U32.to_nat(m)), U32.to_nat(len), Nat.mul(Lemmas.pow2(Local.depth(Local.words(len))), 4n),
    within, Reverse.cap_of(len, limit, size, fits))

def span_bound(+start: U32, +m: U32, +len: U32, +limit: Nat, within: MNat.le(Nat.add(U32.to_nat(start), U32.to_nat(m)), U32.to_nat(len)),
    size: Wire.Bounded(len, limit)) -> MNat.lt(Nat.add(U32.to_nat(start), U32.to_nat(m)), limit):
  +n = U32.to_nat(len)
  MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(start), U32.to_nat(m)), Nat.add(n, 3n), limit,
    MNat.le_trans(Nat.add(U32.to_nat(start), U32.to_nat(m)), n, Nat.add(n, 3n), within, MNat.le_add_right(n, 3n)), size)

def laid(+m: U32, +src_len: U32, +dst_len: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +limit: Nat,
    cs: Wire.Canon(src_len, src), cd: Wire.Canon(dst_len, dst),
    +ssize: Wire.Bounded(src_len, limit), +dsize: Wire.Bounded(dst_len, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +in_src: MNat.le(U32.to_nat(m), U32.to_nat(src_len)),
    +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(dst_len))) ->
    {Model.bytes_of(laid_tree(m, src, dst)) == Copy.over(Model.bytes_of(dst), 9n, Model.take_s(U32.to_nat(m), Model.bytes_of(src))) : String}:
  Copy.copy_model(m, Local.depth(Local.words(src_len)), Local.depth(Local.words(dst_len)), src, dst, 0, 9,
    Wire.shape(src_len, src, cs), Wire.shape(dst_len, dst, cd),
    Reverse.depth_of(src_len, limit, ssize, fits), Reverse.depth_of(dst_len, limit, dsize, fits),
    span_in(0, m, src_len, limit, in_src, ssize, fits), span_in(9, m, dst_len, limit, in_dst, dsize, fits),
    limit, fits, span_bound(0, m, src_len, limit, in_src, ssize), span_bound(9, m, dst_len, limit, in_dst, dsize))

def window(+b: String, +a: Nat, +l: String, fit: MNat.le(a, String.length(b))) ->
    {Model.take_s(String.length(l), Lane.drop_s(a, Copy.over(b, a, l))) == l : String}:
  +p = Model.take_s(a, b)
  +tail = Lane.drop_s(Nat.add(a, String.length(l)), b)
  +rest = l ++ tail
  +lenp : {String.length(p) == a : Nat} = Model.length_take(a, b, fit)
  +dropped : {Lane.drop_s(a, p ++ rest) == rest : String} = (
    %lenp : {Lane.drop_s(_, p ++ rest) == rest : String}
    Model.drop_append_len(p, rest))
  Equal.trans(String, Model.take_s(String.length(l), Lane.drop_s(a, p ++ rest)), Model.take_s(String.length(l), rest), l,
    Equal.cong(String, String, s => Model.take_s(String.length(l), s), Lane.drop_s(a, p ++ rest), rest, dropped),
    Model.take_append_len(l, tail))

def joined(+m: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>,
    over: {Model.bytes_of(laid_tree(m, src, dst)) == Copy.over(Model.bytes_of(dst), 9n, Model.take_s(U32.to_nat(m), Model.bytes_of(src))) : String},
    win: {Model.take_s(U32.to_nat(m), Lane.drop_s(9n, Copy.over(Model.bytes_of(dst), 9n, Model.take_s(U32.to_nat(m), Model.bytes_of(src))))) == Model.take_s(U32.to_nat(m), Model.bytes_of(src)) : String}) ->
    {Model.take_s(U32.to_nat(m), Lane.drop_s(9n, Model.bytes_of(laid_tree(m, src, dst)))) == Model.take_s(U32.to_nat(m), Model.bytes_of(src)) : String}:
  %Equal.sym(String, Model.bytes_of(laid_tree(m, src, dst)), Copy.over(Model.bytes_of(dst), 9n, Model.take_s(U32.to_nat(m), Model.bytes_of(src))), over) :
    {Model.take_s(U32.to_nat(m), Lane.drop_s(9n, _)) == Model.take_s(U32.to_nat(m), Model.bytes_of(src)) : String}
  win

