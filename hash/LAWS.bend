import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./hash.bend as Hash
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as NatP

def same_digests(-a: Bytes.Bytes, -b: Bytes.Bytes, +s32: U32, +s64: Hash.W64, +k0: Hash.W64, +k1: Hash.W64) -> Type:
  {Hash.v32(Hash.fnv1a32(a)) == Hash.v32(Hash.fnv1a32(b)) : U32} &
  {Hash.v64(Hash.fnv1a64(a)) == Hash.v64(Hash.fnv1a64(b)) : Hash.W64} &
  {Hash.v32(Hash.xxh32(a, s32)) == Hash.v32(Hash.xxh32(b, s32)) : U32} &
  {Hash.v64(Hash.xxh64(a, s64)) == Hash.v64(Hash.xxh64(b, s64)) : Hash.W64} &
  {Hash.v64(Hash.siphash13(a, k0, k1)) == Hash.v64(Hash.siphash13(b, k0, k1)) : Hash.W64} &
  {Hash.v64(Hash.siphash24(a, k0, k1)) == Hash.v64(Hash.siphash24(b, k0, k1)) : Hash.W64} &
  {Hash.v32(Hash.crc32(a)) == Hash.v32(Hash.crc32(b)) : U32} &
  {Hash.v32(Hash.adler32(a)) == Hash.v32(Hash.adler32(b)) : U32}

# Hashing with the declared prefix length matches hashing a fresh slice.
# The slice's packed allocation must be able to round up n to whole words.
law dirty_prefix:
  for +len: U32
  for +n: U32
  for buf: Array<U32>
  for +s32: U32
  for +s64: Hash.W64
  for +k0: Hash.W64
  for +k1: Hash.W64
  for +lim: Nat
  for le: NatP.le(U32.to_nat(n), U32.to_nat(len))
  for upper: NatP.le(lim, Lemmas.pow2(32n))
  for fit: NatP.lt(Nat.add(U32.to_nat(n), 3n), lim)
  same_digests(Bytes.Bytes{n, buf}, Bytes.snd(Bytes.slice(Bytes.Bytes{len, buf}, 0, n)), s32, s64, k0, k1)

law str_wrappers:
  for +s: String
  for +seed32: U32
  for +seed64: Hash.W64
  for +k0: Hash.W64
  for +k1: Hash.W64
  {(Hash.fnv1a32.str(s), Hash.fnv1a64.str(s), Hash.xxh32.str(s, seed32), Hash.xxh64.str(s, seed64),
    Hash.siphash13.str(s, k0, k1), Hash.siphash24.str(s, k0, k1), Hash.crc32.str(s), Hash.adler32.str(s)) ==
   (Hash.v32(Hash.fnv1a32(Bytes.from_string(s))), Hash.v64(Hash.fnv1a64(Bytes.from_string(s))),
    Hash.v32(Hash.xxh32(Bytes.from_string(s), seed32)), Hash.v64(Hash.xxh64(Bytes.from_string(s), seed64)),
    Hash.v64(Hash.siphash13(Bytes.from_string(s), k0, k1)), Hash.v64(Hash.siphash24(Bytes.from_string(s), k0, k1)),
    Hash.v32(Hash.crc32(Bytes.from_string(s))), Hash.v32(Hash.adler32(Bytes.from_string(s)))) :
   U32 & Hash.W64 & U32 & Hash.W64 & Hash.W64 & Hash.W64 & U32 & U32}

def b(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)
