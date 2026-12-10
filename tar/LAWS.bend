import Base
import ./tar.bend as Tar
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def length(b: Bytes.Bytes) -> U32:
  Bytes.Bytes{n, a} = b
  n

# Every file payload fits within the archive. A directory has no payload.
def PayloadsFit(es: List<&1, Tar.Entry>, +n: U32) -> Type:
  match es:
    case Nil{}:
      Unit
    case Tar.Dir{name} <> rest:
      PayloadsFit(rest, n)
    case Tar.File{name, data} <> rest:
      {U32.is_le(length(data), n) == True{} : Bool} & PayloadsFit(rest, n)

law decoded_payloads_fit:
  for b: Bytes.Bytes
  for es: List<&1, Tar.Entry>
  for accepted: {Tar.decode(b) == Some{es} : Maybe<&1, List<&1, Tar.Entry>>}
  PayloadsFit(es, length(b))
