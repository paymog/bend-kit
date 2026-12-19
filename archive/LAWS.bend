import Base
import ./archive.bend as Archive
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./crc-packed-proof.bend as CRC
import ./header-proof.bend as Headers

def accepted(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> Bool:
  match r:
    case Fail{e}: False{}
    case Done{b}: True{}

law payload_matches:
  for +size: U32
  for +crc: U32
  for +len: U32
  for a: Array<U32>
  {accepted(Archive.check(size, crc, Done{Bytes.Bytes{len, a}})) ==
    Bool.and(U32.is_eq(len, size), U32.is_eq(Archive.crc32(Bytes.Bytes{len, a}), crc)) : Bool}

law crc32_bitwise:
  for +len: U32
  for buf: Array<U32>
  {Archive.crc32(Bytes.Bytes{len, buf}) == CRC.reference(Bytes.Bytes{len, buf}) : U32}

# Parsing returns the untouched input, plus bounded supported headers or EINVAL.
law headers_checked:
  for +len: U32
  for buf: Array<U32>
  Headers.Contract(len, buf)
