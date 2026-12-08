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

def str(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{c, t}:
      SCon{Chr{c}, str(t)}

def bytes(+xs: List<&2, U32>) -> Bytes.Bytes:
  Bytes.from_string(str(xs))

def b(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

# RFC 1951 §3.2.4: a stored block is copied as is.
law inflate_stored:
  {Z.inflate(bytes([1, 12, 0, 243, 255, 104, 101, 108, 108, 111, 32, 115, 116, 111, 114, 101, 100])) == Some{b("hello stored")} : Maybe<&1, Bytes.Bytes>}

# RFC 1951 §3.2.6: a fixed-Huffman block.
law inflate_fixed:
  {Z.inflate(bytes([203, 72, 205, 201, 201, 7, 0])) == Some{b("hello")} : Maybe<&1, Bytes.Bytes>}

# RFC 1951 §3.2.7: a dynamic-Huffman block.
law inflate_dynamic:
  {Z.inflate(bytes([5, 193, 177, 13, 0, 64, 12, 2, 177, 85, 178, 90, 138, 147, 160, 249, 34, 176, 191, 222, 70, 161, 231, 17, 135, 27, 112, 226, 29, 24, 222, 2, 162, 212, 183, 31])) == Some{b("ehsetri hereitseeissia ee enaeeehetetira")} : Maybe<&1, Bytes.Bytes>}

# A stream cut short is not a stream.
law inflate_truncated:
  {Z.inflate(bytes([203, 72, 205, 201, 201, 87, 40, 207, 47, 202, 73, 81, 200])) == None{} : Maybe<&1, Bytes.Bytes>}

# RFC 1952 §2.3: FNAME is skipped up to its zero byte.
law gunzip_fname:
  {Z.gunzip(bytes([31, 139, 8, 8, 0, 0, 0, 0, 2, 255, 97, 46, 116, 120, 116, 0, 203, 75, 204, 77, 77, 81, 72, 202, 79, 169, 204, 27, 210, 44, 0, 219, 138, 47, 170, 200, 0, 0, 0])) == Some{b(String.repeat("named body", 20n))} : Maybe<&1, Bytes.Bytes>}

# RFC 1952 §2.3: FEXTRA, FNAME, FCOMMENT and FHCRC together.
law gunzip_all_flags:
  {Z.gunzip(bytes([31, 139, 8, 30, 0, 0, 0, 0, 0, 255, 6, 0, 65, 66, 2, 0, 104, 105, 110, 46, 116, 120, 116, 0, 99, 111, 109, 109, 101, 110, 116, 0, 241, 55, 75, 203, 73, 76, 47, 86, 200, 207, 6, 0, 76, 161, 200, 174, 8, 0, 0, 0])) == Some{b("flags ok")} : Maybe<&1, Bytes.Bytes>}

# RFC 1952 §2.2: members decode in turn, and their outputs join.
law gunzip_members:
  {Z.gunzip(bytes([31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 203, 72, 205, 201, 201, 87, 0, 0, 246, 249, 129, 237, 6, 0, 0, 0, 31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 75, 175, 202, 44, 0, 0, 242, 92, 233, 58, 4, 0, 0, 0])) == Some{b("hello gzip")} : Maybe<&1, Bytes.Bytes>}

# Bytes after a member that do not start a member are rejected.
law gunzip_junk:
  {Z.gunzip(bytes([31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 203, 72, 205, 201, 201, 87, 0, 0, 246, 249, 129, 237, 6, 0, 0, 0, 106, 117, 110, 107])) == None{} : Maybe<&1, Bytes.Bytes>}

# RFC 1950: a zlib stream.
law unzlib_ok:
  {Z.unzlib(bytes([120, 156, 203, 72, 205, 201, 201, 87, 168, 202, 201, 76, 82, 40, 207, 47, 202, 73, 1, 0, 52, 90, 6, 46])) == Some{b("hello zlib world")} : Maybe<&1, Bytes.Bytes>}

# RFC 1951 §3.2.5: length/distance pairs copy from earlier output, overlapping included.
law inflate_matches:
  {Z.inflate(bytes([43, 201, 72, 85, 40, 44, 205, 76, 206, 86, 72, 42, 202, 47, 207, 83, 72, 203, 175, 80, 200, 42, 205, 45, 40, 86, 200, 47, 75, 45, 82, 40, 1, 74, 231, 36, 86, 85, 42, 164, 228, 167, 235, 129, 121, 163, 138, 71, 21, 143, 42, 30, 85, 60, 170, 120, 84, 241, 48, 82, 12, 0])) == Some{b(String.repeat("the quick brown fox jumps over the lazy dog. ", 40n))} : Maybe<&1, Bytes.Bytes>}
