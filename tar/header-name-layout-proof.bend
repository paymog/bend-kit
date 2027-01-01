import Base
import ./frame-write-proof.bend as F
import ./header-name-write-proof.bend as W
import ./pax-record-layout-proof.bend as C
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Bytes
import ../bytes/canonical-model.bend as M
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
import ../bytes/reverse-proof.bend as R
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Copied(+k: U32, +t: Tree.Tree<U32>, +z: Tree.Tree<U32>) -> Data:
  {M.bytes_of(Packed.copy(k, t, z, 0, 0)) == M.take_s(U32.to_nat(k), M.bytes_of(t)) ++ Lane.drop_s(U32.to_nat(k), M.bytes_of(z)) : String}

def name_bytes(+n: U32, +k: U32, +t: Tree.Tree<U32>, +z: Tree.Tree<U32>, +d: Nat, +lim: Nat,
    +c: C.Canon(n, t), +room: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +le: N.le(U32.to_nat(k), U32.to_nat(n)), zd: N.lt(d, 31n),
    +fit: N.le(U32.to_nat(k), Nat.mul(L.pow2(d), 4n)), zs: Shape.shape(d, Packed.as_bits(z))) -> Copied(k, t, z):
  +ds = Bytes.depth(Bytes.words(n))
  +src = N.le_trans(U32.to_nat(k), U32.to_nat(n), Nat.mul(L.pow2(ds), 4n), le, R.cap_of(n, lim, room, hu))
  +lt_n = N.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), lim, N.le_add_right(U32.to_nat(n), 3n), room)
  W.layout(k, t, z, ds, d, lim, Shape.shape_copy(ds, Packed.as_bits(t), C.shape(n, t, c)), zs,
    R.depth_of(n, lim, room, hu), zd, src, fit, N.lt_of_le_of_lt(U32.to_nat(k), U32.to_nat(n), lim, le, lt_n), hu)

def copied_size(+n: U32, +k: U32, +t: Tree.Tree<U32>, +lim: Nat,
    +c: C.Canon(n, t), +room: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +le: N.le(U32.to_nat(k), U32.to_nat(n))) -> {String.length(M.take_s(U32.to_nat(k), M.bytes_of(t))) == U32.to_nat(k) : Nat}:
  +d = Bytes.depth(Bytes.words(n))
  +s = M.bytes_of(t)
  +w = Nat.mul(L.pow2(d), 4n)
  M.length_take(U32.to_nat(k), s,
    (%Equal.sym(Nat, String.length(s), w, M.len_bytes(d, t, C.shape(n, t, c))) : N.le(U32.to_nat(k), _);
     N.le_trans(U32.to_nat(k), U32.to_nat(n), w, le, R.cap_of(n, lim, room, hu))))

def zero_at(+k: U32, +t: Tree.Tree<U32>, +i: U32, +eq: Copied(k, t, Packed.alloc(512)),
    len: {String.length(M.take_s(U32.to_nat(k), M.bytes_of(t))) == U32.to_nat(k) : Nat},
    placed: N.le(U32.to_nat(k), U32.to_nat(i)), inside: N.lt(U32.to_nat(i), Nat.mul(L.pow2(7n), 4n))) ->
    {Packed.peek(F.named(k, t), i) == 0 : U32}:
  +s = M.take_s(U32.to_nat(k), M.bytes_of(t))
  W.zero_at_model(k, F.named(k, t), i, s, M.bytes_of(Packed.alloc(512)), 7n, eq, W.shape(k, t), {==}, inside,
    (%Equal.sym(Nat, String.length(s), U32.to_nat(k), len) : N.le(_, U32.to_nat(i)); placed), Pad.zero_fresh(7n))
