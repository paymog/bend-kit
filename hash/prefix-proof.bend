import Base
import ./hash.bend as H
import ./LAWS.bend as Laws
import ./slice-prefix-proof.bend as S
import ./prefix-bytewise-proof.bend as B
import ./prefix-xx32-proof.bend as X32
import ./prefix-xx64-proof.bend as X64
import ./prefix-sip-proof.bend as Sip
import ./prefix-crc-proof.bend as CRC
import ../lemmas/array.bend as A
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def v32(a: Bytes.Bytes & U32, b: Bytes.Bytes & U32, e: {Pair.snd(Bytes.Bytes, U32, a) == Pair.snd(Bytes.Bytes, U32, b) : U32}) ->
    {H.v32(a) == H.v32(b) : U32}:
  match a b:
    case Tuple{x, h} Tuple{y, k}: e

def v64(a: Bytes.Bytes & H.W64, b: Bytes.Bytes & H.W64, e: {Pair.snd(Bytes.Bytes, H.W64, a) == Pair.snd(Bytes.Bytes, H.W64, b) : H.W64}) ->
    {H.v64(a) == H.v64(b) : H.W64}:
  match a b:
    case Tuple{x, h} Tuple{y, k}: e

def adler(a: Bytes.Bytes & H.Adler, b: Bytes.Bytes & H.Adler,
    e: {Pair.snd(Bytes.Bytes, H.Adler, a) == Pair.snd(Bytes.Bytes, H.Adler, b) : H.Adler}) ->
    {H.v32(H.adler.fin(a)) == H.v32(H.adler.fin(b)) : U32}:
  match a b:
    case Tuple{x, h} Tuple{y, k}:
      Equal.cong(H.Adler, U32, H.adler.pack, h, k, e)

def tree(+t: A.Tree<U32>, +n: U32, +s32: U32, +s64: H.W64, +k0: H.W64, +k1: H.W64, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    Laws.same_digests(B.bytes(n, t), B.bytes(n, S.copy(n, t)), s32, s64, k0, k1):
  +u = S.copy(n, t)
  (v32(H.fnv1a32(B.bytes(n, t)), H.fnv1a32(B.bytes(n, u)),
     B.hash(~U32, ~H.fnv32.byte, ~H.fnv32.word, n, t, 2166136261, lim, hu, fit)),
   v64(H.fnv1a64(B.bytes(n, t)), H.fnv1a64(B.bytes(n, u)),
     B.hash(~H.W64, ~H.fnv64.byte, ~H.fnv64.word, n, t, H.W64{3421674724, 2216829733}, lim, hu, fit)),
    X32.hash(t, n, s32, lim, hu, fit), X64.hash(t, n, s64, lim, hu, fit),
    Sip.hash(~1n, ~3n, t, n, k0, k1, lim, hu, fit), Sip.hash(~2n, ~4n, t, n, k0, k1, lim, hu, fit),
   CRC.hash(t, n, lim, hu, fit),
   adler(H.bytewise(~H.Adler, ~H.adler.step, ~H.adler.add, B.bytes(n, t), H.Adler{1, 0, 1388}),
     H.bytewise(~H.Adler, ~H.adler.step, ~H.adler.add, B.bytes(n, u), H.Adler{1, 0, 1388}),
     B.hash(~H.Adler, ~H.adler.step, ~H.adler.add, n, t, H.Adler{1, 0, 1388}, lim, hu, fit)))

def tree_slice(+len: U32, +n: U32, +t: A.Tree<U32>, +s32: U32, +s64: H.W64, +k0: H.W64, +k1: H.W64, +lim: Nat,
    le: N.le(U32.to_nat(n), U32.to_nat(len)), hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    Laws.same_digests(B.bytes(n, t), Bytes.snd(Bytes.slice(B.bytes(len, t), 0, n)), s32, s64, k0, k1):
  %Equal.sym(Bytes.Bytes, Bytes.snd(Bytes.slice(B.bytes(len, t), 0, n)), B.bytes(n, S.copy(n, t)), S.slice(len, n, t, le)) :
    Laws.same_digests(B.bytes(n, t), _, s32, s64, k0, k1)
  tree(t, n, s32, s64, k0, k1, lim, hu, fit)

def from_snapshot(+len: U32, +n: U32, -buf: Array<U32>, +s32: U32, +s64: H.W64, +k0: H.W64, +k1: H.W64, +lim: Nat,
    le: N.le(U32.to_nat(n), U32.to_nat(len)), hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim), snap: A.Snapshot(U32, buf)) ->
    Laws.same_digests(Bytes.Bytes{n, buf}, Bytes.snd(Bytes.slice(Bytes.Bytes{len, buf}, 0, n)), s32, s64, k0, k1):
  match snap:
    case Tuple{+t, Tuple{e, u}}:
      %e : Laws.same_digests(Bytes.Bytes{n, _}, Bytes.snd(Bytes.slice(Bytes.Bytes{len, _}, 0, n)), s32, s64, k0, k1)
      tree_slice(len, n, t, s32, s64, k0, k1, lim, le, hu, fit)

def hash(+len: U32, +n: U32, buf: Array<U32>, +s32: U32, +s64: H.W64, +k0: H.W64, +k1: H.W64, +lim: Nat,
    le: N.le(U32.to_nat(n), U32.to_nat(len)), hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    Laws.same_digests(Bytes.Bytes{n, buf}, Bytes.snd(Bytes.slice(Bytes.Bytes{len, buf}, 0, n)), s32, s64, k0, k1):
  from_snapshot(len, n, buf, s32, s64, k0, k1, lim, le, hu, fit, A.snapshot(U32, buf))
