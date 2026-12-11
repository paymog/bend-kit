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

def octets(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, octets(t)}

def empty_headers(r: Bytes.Bytes & Result<&1, &1, U32 & String, List<&2, Archive.Header>>) -> Bool:
  (b, out) = r
  match out:
    case Fail{e}:
      False{}
    case Done{xs}:
      match xs:
        case Nil{}:
          True{}
        case Con{h, t}:
          False{}

law empty_zip:
  {empty_headers(Archive.headers(Bytes.from_string(octets([80, 75, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])))) == True{} : Bool}

