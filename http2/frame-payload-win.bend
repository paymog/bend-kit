# The window equation, alone, shaped for Payload.joined.
# bendlang/bend#1071: do not call Payload.laid from this file.
import Base
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as Model
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/lane-proof.bend as Lane
import ../bytes/copy-model.bend as Copy
import ../lemmas/array.bend as Tree
import ./frame-bytes-proof.bend as Wire
import ./frame-payload-proof.bend as Payload
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def room(+k: Nat, +n: U32, +t: Tree.Tree<U32>, +limit: Nat, c: Wire.Canon(n, t), +b: Wire.Bounded(n, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +h: MNat.le(k, U32.to_nat(n))) ->
    MNat.le(k, String.length(Model.bytes_of(t))):
  +cap = Nat.mul(Lemmas.pow2(Local.depth(Local.words(n))), 4n)
  %Equal.sym(Nat, String.length(Model.bytes_of(t)), cap, Model.len_bytes(Local.depth(Local.words(n)), t, Wire.shape(n, t, c))) :
    MNat.le(k, _)
  MNat.le_trans(k, U32.to_nat(n), cap, h, Reverse.cap_of(n, limit, b, fits))

def nine(+m: U32, +dst_len: U32, +in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(dst_len))) ->
    MNat.le(9n, U32.to_nat(dst_len)):
  MNat.le_trans(9n, Nat.add(9n, U32.to_nat(m)), U32.to_nat(dst_len), MNat.le_add_right(9n, U32.to_nat(m)), in_dst)

def win(+m: U32, +src_len: U32, +dst_len: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +limit: Nat,
    cs: Wire.Canon(src_len, src), cd: Wire.Canon(dst_len, dst),
    ssize: Wire.Bounded(src_len, limit), dsize: Wire.Bounded(dst_len, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)),
    in_src: MNat.le(U32.to_nat(m), U32.to_nat(src_len)),
    in_dst: MNat.le(Nat.add(9n, U32.to_nat(m)), U32.to_nat(dst_len))) ->
    {Model.take_s(U32.to_nat(m), Lane.drop_s(9n, Copy.over(Model.bytes_of(dst), 9n, Model.take_s(U32.to_nat(m), Model.bytes_of(src))))) ==
      Model.take_s(U32.to_nat(m), Model.bytes_of(src)) : String}:
  +src_room = room(U32.to_nat(m), src_len, src, limit, cs, ssize, fits, in_src)
  +dst_fit = room(9n, dst_len, dst, limit, cd, dsize, fits, nine(m, dst_len, in_dst))
  %Model.length_take(U32.to_nat(m), Model.bytes_of(src), src_room) :
    {Model.take_s(_, Lane.drop_s(9n, Copy.over(Model.bytes_of(dst), 9n, Model.take_s(U32.to_nat(m), Model.bytes_of(src))))) ==
      Model.take_s(U32.to_nat(m), Model.bytes_of(src)) : String}
  Payload.window(Model.bytes_of(dst), 9n, Model.take_s(U32.to_nat(m), Model.bytes_of(src)), dst_fit)
