import Base
import ./LAWS.bend as Laws
import ./archive.bend as Archive
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./crc-packed-proof.bend as CRC
import ./header-proof.bend as Headers

def crc_flag(ok: Bool, b: Bytes.Bytes) -> {Laws.accepted(Archive.check.crc.of(ok, b)) == ok : Bool}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def crc_result(r: Bytes.Bytes & U32, +crc: U32) ->
    {Laws.accepted(Archive.check.crc(r, crc)) == U32.is_eq(Archive.crc.value(r), crc) : Bool}:
  match r:
    case Tuple{b, +v}:
      crc_flag(U32.is_eq(v, crc), b)

def length_result(ok: Bool, b: Bytes.Bytes, +crc: U32) ->
    {Laws.accepted(Archive.check.len.of(ok, b, crc)) == Bool.and(ok, U32.is_eq(Archive.crc32(b), crc)) : Bool}:
  match ok:
    case False{}: {==}
    case True{}: crc_result(Archive.crc.bytes(b), crc)

def Laws.payload_matches(size, crc, len, a):
  length_result(U32.is_eq(len, size), Bytes.Bytes{len, a}, crc)

def Laws.headers_checked(len, buf):
  Headers.inspect(len, buf)

def Laws.empty_zip():
  {==}

def Laws.crc32_bitwise(len, buf):
  CRC.all_inputs(len, buf)
