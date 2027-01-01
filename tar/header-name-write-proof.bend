import Base
import ./frame-write-proof.bend as Frame
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bytes/copy-model.bend as Copy
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shape_at(+n: U32, +src: Tree.Tree<U32>, +d: Nat, +z: Tree.Tree<U32>, sh: Shape.shape(d, Packed.as_bits(z))) ->
    Shape.shape(d, Packed.as_bits(Packed.copy(n, src, z, 0, 0))):
  Packed.copy_shape(d, n, src, z, 0, 0, sh)

def shape(+n: U32, +src: Tree.Tree<U32>) -> Shape.shape(7n, Packed.as_bits(Frame.named(n, src))):
  shape_at(n, src, 7n, Packed.alloc(512), Packed.fresh_shape(7n))

def layout_raw(+n: U32, +src: Tree.Tree<U32>, +z: Tree.Tree<U32>, +ds: Nat, +dd: Nat, +lim: Nat,
    sh: Shape.shape(ds, Packed.as_bits(src)), zh: Shape.shape(dd, Packed.as_bits(z)),
    hd: N.lt(ds, 31n), zd: N.lt(dd, 31n), cs: N.le(U32.to_nat(n), Nat.mul(L.pow2(ds), 4n)),
    cd: N.le(U32.to_nat(n), Nat.mul(L.pow2(dd), 4n)), +hn: N.lt(U32.to_nat(n), lim), hu: N.le(lim, L.pow2(32n))) ->
    {M.bytes_of(Packed.copy(n, src, z, 0, 0)) == M.take_s(U32.to_nat(n), M.bytes_of(src)) ++ Lane.drop_s(String.length(M.take_s(U32.to_nat(n), M.bytes_of(src))), M.bytes_of(z)) : String}:
  Copy.copy_model(n, ds, dd, src, z, 0, 0, sh, zh, hd, zd, cs, cd, lim, hu, hn, hn)

def layout(+n: U32, +src: Tree.Tree<U32>, +z: Tree.Tree<U32>, +ds: Nat, +dd: Nat, +lim: Nat,
    sh: Shape.shape(ds, Packed.as_bits(src)) & Shape.shape(ds, Packed.as_bits(src)), zh: Shape.shape(dd, Packed.as_bits(z)),
    hd: N.lt(ds, 31n), zd: N.lt(dd, 31n), +cs: N.le(U32.to_nat(n), Nat.mul(L.pow2(ds), 4n)),
    cd: N.le(U32.to_nat(n), Nat.mul(L.pow2(dd), 4n)), hn: N.lt(U32.to_nat(n), lim), hu: N.le(lim, L.pow2(32n))) ->
    {M.bytes_of(Packed.copy(n, src, z, 0, 0)) == M.take_s(U32.to_nat(n), M.bytes_of(src)) ++ Lane.drop_s(U32.to_nat(n), M.bytes_of(z)) : String}:
  (a, b) = sh
  +s = M.bytes_of(src)
  +nn = U32.to_nat(n)
  +pre = M.take_s(nn, s)
  +zero = M.bytes_of(z)
  +sz = M.length_take(nn, s,
    (%Equal.sym(Nat, String.length(s), Nat.mul(L.pow2(ds), 4n), M.len_bytes(ds, src, a)) : N.le(nn, _); cs))
  %sz : {M.bytes_of(Packed.copy(n, src, z, 0, 0)) == pre ++ Lane.drop_s(_, zero) : String}
  layout_raw(n, src, z, ds, dd, lim, b, zh, hd, zd, cs, cd, hn, hu)

def zero_byte(k: Nat, +s: String, z: Lane.Zero(s)) -> {M.byte_at(s, k) == 0 : U32}:
  match k s:
    case _ SNil{}: {==}
    case 0n SCon{Chr{+b}, tail}:
      (h, r) = z
      h
    case 1n+p SCon{Chr{b}, tail}:
      (h, r) = z
      zero_byte(p, tail, r)

def zero_at_model(+n: U32, +t: Tree.Tree<U32>, +i: U32, +pre: String, +z: String, +d: Nat,
    +e: {M.bytes_of(t) == pre ++ Lane.drop_s(U32.to_nat(n), z) : String},
    sh: Shape.shape(d, Packed.as_bits(t)), hd: N.lt(d, 31n), fit: N.lt(U32.to_nat(i), Nat.mul(L.pow2(d), 4n)),
    after: N.le(String.length(pre), U32.to_nat(i)), zeros: Lane.Zero(z)) ->
    {Packed.peek(t, i) == 0 : U32}:
  +q = U32.to_nat(i)
  +s = M.bytes_of(t)
  +rest = Lane.drop_s(U32.to_nat(n), z)
  %Equal.sym(U32, Packed.peek(t, i), M.byte_at(s, q), M.peek_bytes(d, t, i, Nat.is_lt(q, M.half_bytes(d)), {==}, M.triple(d, t, sh), hd, fit)) :
    {_ == 0 : U32}
  %Equal.sym(String, s, pre ++ rest, e) : {M.byte_at(_, q) == 0 : U32}
  %Equal.sym(U32, M.byte_at(pre ++ rest, q), M.byte_at(rest, Nat.sub(q, String.length(pre))), M.byte_at_right(pre, rest, q, after)) : {_ == 0 : U32}
  zero_byte(Nat.sub(q, String.length(pre)), rest, Pad.zero_drop(U32.to_nat(n), z, zeros))
