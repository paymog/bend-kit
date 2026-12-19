import Base
import ./zlib.bend as Z
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import ../bytes/bytes.bend as LB
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Inflating undoes deflating, for every canonical buffer under 64 MiB. canonical is the bytes
# checkout's: the pinned hub bytes predates it.
law deflate_roundtrip:
  for +len: U32
  for buf: Array<U32>
  for valid: {LB.canonical(LB.Bytes{len, buf}) == True{} : Bool}
  for bound: MNat.lt(U32.to_nat(len), Lemmas.pow2(26n))
  {Z.inflate(Z.deflate(Bytes.Bytes{len, buf})) == Some{Bytes.Bytes{len, buf}} : Maybe<&1, Bytes.Bytes>}

law gzip_roundtrip:
  for +len: U32
  for buf: Array<U32>
  for valid: {LB.canonical(LB.Bytes{len, buf}) == True{} : Bool}
  for bound: MNat.lt(U32.to_nat(len), Lemmas.pow2(26n))
  {Z.gunzip(Z.gzip(Bytes.Bytes{len, buf})) == Some{Bytes.Bytes{len, buf}} : Maybe<&1, Bytes.Bytes>}

law zlib_roundtrip:
  for +len: U32
  for buf: Array<U32>
  for valid: {LB.canonical(LB.Bytes{len, buf}) == True{} : Bool}
  for bound: MNat.lt(U32.to_nat(len), Lemmas.pow2(26n))
  {Z.unzlib(Z.zlib(Bytes.Bytes{len, buf})) == Some{Bytes.Bytes{len, buf}} : Maybe<&1, Bytes.Bytes>}

# A gzip member produced for a canonical buffer under 64 MiB decodes exactly
# when both its CRC-32 and ISIZE match, including deliberately corrupted trailers.
law gzip_integrity:
  for +len: U32
  for buf: Array<U32>
  for +crc: U32
  for +size: U32
  for valid: {LB.canonical(LB.Bytes{len, buf}) == True{} : Bool}
  for bound: MNat.lt(U32.to_nat(len), Lemmas.pow2(26n))
  {Z.gunzip(Z.gz.put(Bytes.Bytes{len, buf}, crc, size)) == Z.keep(Bool.and(U32.is_eq(crc, Pair.snd(Bytes.Bytes, U32, Hash.crc32(Bytes.Bytes{len, buf}))), U32.is_eq(size, len)), Bytes.Bytes{len, buf}) : Maybe<&1, Bytes.Bytes>}

# The same guarantee for a zlib stream, whose trailer is Adler-32.
law zlib_integrity:
  for +len: U32
  for buf: Array<U32>
  for +adler: U32
  for valid: {LB.canonical(LB.Bytes{len, buf}) == True{} : Bool}
  for bound: MNat.lt(U32.to_nat(len), Lemmas.pow2(26n))
  {Z.unzlib(Z.zl.put((Bytes.Bytes{len, buf}, adler))) == Z.keep(U32.is_eq(adler, Pair.snd(Bytes.Bytes, U32, Hash.adler32(Bytes.Bytes{len, buf}))), Bytes.Bytes{len, buf}) : Maybe<&1, Bytes.Bytes>}

# RFC 1951 §3.2.3: a first block of reserved type 3 is rejected, with either BFINAL
# value and regardless of the remaining bytes.
law inflate_bad_type:
  for +len: U32
  for buf: Array<U32>
  for +header: U32
  for reserved: {U32.shr(header) == 3 : U32}
  for read: {Pair.snd(Bits.Reader, Maybe<&2, U32>, Bits.Reader.lsb(Bits.Reader.at(len, buf, 0n), 3)) == Some{header} : Maybe<&2, U32>}
  {Z.inflate(Bytes.Bytes{len, buf}) == None{} : Maybe<&1, Bytes.Bytes>}

# Even when the first member's body fully decodes, the no-flags gzip header
# emitted by gzip requires all eight trailer bytes.
law gzip_trailer_truncated:
  for +len: U32
  for buf: Array<U32>
  for +at: U32
  for out: Bytes.Bytes
  for header: {Z.wrap.read(Bytes.Bytes{len, buf}, 0, 32) == (Bytes.Bytes{len, buf}, Some{559903}) : Bytes.Bytes & Maybe<&2, U32>}
  for body: {Z.inflate.at(Bytes.Bytes{len, buf}, 10) == Some{Z.Inflated{out, Bytes.Bytes{len, buf}, at}} : Maybe<&1, Z.Inflated>}
  for short: MNat.lt(U32.to_nat(len), Nat.add(U32.to_nat(at), 8n))
  {Z.gunzip(Bytes.Bytes{len, buf}) == None{} : Maybe<&1, Bytes.Bytes>}
