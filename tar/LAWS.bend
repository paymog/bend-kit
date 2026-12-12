import Base
import ./archive-entry-canonical-proof.bend as Canon
import ./tar.bend as Tar
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def length(b: Bytes.Bytes) -> U32:
  Bytes.Bytes{n, a} = b
  n

def payload(archive: Bytes.Bytes, +pos: U32, +size: U32) -> Bytes.Bytes:
  Bytes.Bytes{len, a} = archive
  Pair.snd(Bytes.Bytes, Bytes.Bytes, Bytes.slice.at(len, a, pos, size))

# Every file is the exact payload of an in-bounds archive range.
def PayloadsFit(es: List<&1, Tar.Entry>, -archive: Bytes.Bytes) -> Type:
  match es:
    case Nil{}:
      Unit
    case Tar.Dir{name} <> rest:
      PayloadsFit(rest, archive)
    case Tar.File{name, data} <> rest:
      &pos: U32 ->
        {Bytes.fits(length(archive), pos, length(data)) == True{} : Bool} &
        {data == payload(archive, pos, length(data)) : Bytes.Bytes} &
        PayloadsFit(rest, archive)

law decoded_payloads_fit:
  for b: Bytes.Bytes
  for es: List<&1, Tar.Entry>
  for accepted: {Tar.decode(b) == Some{es} : Maybe<&1, List<&1, Tar.Entry>>}
  PayloadsFit(es, b)

# On successful encoding, canonical names and file contents survive exactly.
law roundtrip:
  for es: List<&1, Tar.Entry>
  for b: Bytes.Bytes
  for canonical: Canon.list(es)
  for accepted: {Tar.encode(es) == Some{b} : Maybe<&1, Bytes.Bytes>}
  {Tar.decode(b) == Some{es} : Maybe<&1, List<&1, Tar.Entry>>}
