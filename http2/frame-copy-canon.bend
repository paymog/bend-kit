import Base
import ./frame-bytes-proof.bend as Wire
import ./frame-payload-proof.bend as Payload
import ../bytes/bytes.bend as Bytes
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/copy-model.bend as Copy
import ../bytes/lane-proof.bend as Lane
import ../bytes/reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def tail(+b: String, +p: String, h: MNat.le(9n, String.length(b))) ->
    {Lane.drop_s(9n+String.length(p), Copy.over(b, 9n, p)) == Lane.drop_s(9n+String.length(p), b) : String}:
  +head = Model.take_s(9n, b)
  +rest = Lane.drop_s(9n+String.length(p), b)
  %Model.length_take(9n, b, h) :
    {Lane.drop_s(Nat.add(_, String.length(p)), head ++ (p ++ rest)) == rest : String}
  %Equal.sym(String, Lane.drop_s(Nat.add(String.length(head), String.length(p)), head ++ (p ++ rest)), Lane.drop_s(String.length(p), p ++ rest),
      Copy.drop_len_add(head, String.length(p), p ++ rest)) : {_ == rest : String}
  Model.drop_append_len(p, rest)

def padding(+len: U32, +n: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>,
    +count: {U32.to_nat(n) == 9n+U32.to_nat(len) : Nat},
    +prefix: {String.length(Model.take_s(U32.to_nat(len), Model.bytes_of(src))) == U32.to_nat(len) : Nat},
    space: MNat.le(9n, String.length(Model.bytes_of(dst))),
    over: {Model.bytes_of(Payload.laid_tree(len, src, dst)) == Copy.over(Model.bytes_of(dst), 9n, Model.take_s(U32.to_nat(len), Model.bytes_of(src))) : String},
    zero: Lane.Zero(Lane.drop_s(U32.to_nat(n), Model.bytes_of(dst)))) ->
    Lane.Zero(Lane.drop_s(U32.to_nat(n), Model.bytes_of(Payload.laid_tree(len, src, dst)))):
  +p = Model.take_s(U32.to_nat(len), Model.bytes_of(src))
  +b = Model.bytes_of(dst)
  %Equal.sym(String, Model.bytes_of(Payload.laid_tree(len, src, dst)), Copy.over(b, 9n, p), over) : Lane.Zero(Lane.drop_s(U32.to_nat(n), _))
  %Equal.sym(Nat, U32.to_nat(n), 9n+U32.to_nat(len), count) : Lane.Zero(Lane.drop_s(_, Copy.over(b, 9n, p)))
  %prefix : Lane.Zero(Lane.drop_s(9n+_, Copy.over(b, 9n, p)))
  %Equal.sym(String, Lane.drop_s(9n+String.length(p), Copy.over(b, 9n, p)), Lane.drop_s(9n+String.length(p), b), tail(b, p, space)) : Lane.Zero(_)
  %Equal.sym(Nat, String.length(p), U32.to_nat(len), prefix) : Lane.Zero(Lane.drop_s(9n+_, b))
  %count : Lane.Zero(Lane.drop_s(_, b))
  zero

def canonical(+len: U32, +n: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +lim: Nat,
    cd: Wire.Canon(n, dst), bound: Wire.Bounded(n, lim), fits: MNat.le(lim, Lemmas.pow2(32n)),
    zero: Lane.Zero(Lane.drop_s(U32.to_nat(n), Model.bytes_of(Payload.laid_tree(len, src, dst))))) ->
    Wire.Canon(n, Payload.laid_tree(len, src, dst)):
  Reverse.canonical_tree(n, Payload.laid_tree(len, src, dst), lim, bound, fits,
    Packed.copy_shape(Bytes.depth(Bytes.words(n)), len, src, dst, 0, 9, Wire.shape(n, dst, cd)), zero)

def room_string(+at: Nat, +n: U32, +t: Tree.Tree<U32>, +lim: Nat, canon: Wire.Canon(n, t),
    bound: Wire.Bounded(n, lim), fits: MNat.le(lim, Lemmas.pow2(32n)), room: MNat.le(at, U32.to_nat(n))) ->
    MNat.le(at, String.length(Model.bytes_of(t))):
  +d = Bytes.depth(Bytes.words(n))
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  %Equal.sym(Nat, String.length(Model.bytes_of(t)), cap, Model.len_bytes(d, t, Wire.shape(n, t, canon))) : MNat.le(at, _)
  MNat.le_trans(at, U32.to_nat(n), cap, room, Reverse.cap_of(n, lim, bound, fits))

def zero_padding(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, +canon: Wire.Canon(n, t),
    bound: Wire.Bounded(n, lim), fits: MNat.le(lim, Lemmas.pow2(32n))) -> Lane.Zero(Lane.drop_s(U32.to_nat(n), Model.bytes_of(t))):
  +d = Bytes.depth(Bytes.words(n))
  +h = Model.and_right(U32.is_le(n, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), n), canon)
  Model.canon_zero(d, t, n, U32.is_lt(n, Model.half_u(d)), {==}, Model.triple(d, t, Wire.shape(n, t, canon)),
    Reverse.depth_of(n, lim, bound, fits), h)

def from_overlay(+len: U32, +n: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +lim: Nat,
    cs: Wire.Canon(len, src), +cd: Wire.Canon(n, dst), bs: Wire.Bounded(len, lim), +bd: Wire.Bounded(n, lim),
    +fits: MNat.le(lim, Lemmas.pow2(32n)), room: MNat.le(9n, U32.to_nat(n)), count: {U32.to_nat(n) == 9n+U32.to_nat(len) : Nat},
    over: {Model.bytes_of(Payload.laid_tree(len, src, dst)) == Copy.over(Model.bytes_of(dst), 9n, Model.take_s(U32.to_nat(len), Model.bytes_of(src))) : String}) ->
    Wire.Canon(n, Payload.laid_tree(len, src, dst)):
  +k = U32.to_nat(len)
  +prefix = Model.length_take(k, Model.bytes_of(src), room_string(k, len, src, lim, cs, bs, fits, MNat.le_refl(k)))
  space = room_string(9n, n, dst, lim, cd, bd, fits, room)
  zero = zero_padding(n, dst, lim, cd, bd, fits)
  canonical(len, n, src, dst, lim, cd, bd, fits, padding(len, n, src, dst, count, prefix, space, over, zero))
