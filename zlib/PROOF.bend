import Base
import ./zlib.bend as Z
import ./LAWS.bend as Laws
import ./roundtrip-proof.bend as RtProof
import ./wrapper-proof.bend as Wrapper
import ./malformed-proof.bend as Bad
import ../lemmas/array.bend as Tree
# The round-trip proof layers; importing them makes this file's check cover them.
import ./stream-proof.bend as StreamProof
import ./es-proof.bend as EsProof
import ./bw-proof.bend as BwProof

def Laws.deflate_roundtrip(len, buf, valid, bound):
  RtProof.law_of(len, buf, valid, bound, Tree.snapshot(U32, buf), Tree.snapshot(U32, Array.new(U32, 15n, 0)))

def Laws.gzip_roundtrip(len, buf, valid, bound):
  Wrapper.public_law(True{}, len, buf, valid, 26n, {==}, bound, Tree.snapshot(U32, buf), Tree.snapshot(U32, Array.new(U32, 15n, 0)))

def Laws.zlib_roundtrip(len, buf, valid, bound):
  Wrapper.public_law(False{}, len, buf, valid, 26n, {==}, bound, Tree.snapshot(U32, buf), Tree.snapshot(U32, Array.new(U32, 15n, 0)))

def Laws.gzip_integrity(len, buf, crc, size, valid, bound):
  Wrapper.law_of(Wrapper.Gzip{size}, len, buf, crc, valid, 26n, {==}, bound, Tree.snapshot(U32, buf), Tree.snapshot(U32, Array.new(U32, 15n, 0)))

def Laws.zlib_integrity(len, buf, adler, valid, bound):
  Wrapper.law_of(Wrapper.Zlib{}, len, buf, adler, valid, 26n, {==}, bound, Tree.snapshot(U32, buf), Tree.snapshot(U32, Array.new(U32, 15n, 0)))

def Laws.inflate_bad_type(len, buf, header, reserved, read):
  Bad.reserved_start(U32.is_le(0, len), len, buf, header, reserved, read)

def Laws.gzip_trailer_truncated(len, buf, at, out, header, body, short):
  Bad.gz_truncated(len, buf, at, out, header, body, short)

def Laws.inflate_stored():
  {==}

def Laws.inflate_fixed():
  {==}

def Laws.inflate_dynamic():
  {==}

def Laws.inflate_truncated():
  {==}

def Laws.gunzip_fname():
  {==}

def Laws.gunzip_all_flags():
  {==}

def Laws.gunzip_members():
  {==}

def Laws.gunzip_junk():
  {==}

def Laws.unzlib_ok():
  {==}

def Laws.inflate_matches():
  {==}
