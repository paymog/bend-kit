# Empty HPACK text encodes and decodes to itself. Concrete, no bit-list import.
import Base
import ./huffman.bend as Huff
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def unwrap(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case Some{b}:
      b
    case None{}:
      Bytes.new(0)

def round() -> {Huff.decode(unwrap(Huff.encode(""))) == Some{""} : Maybe<&2, String>}:
  {==}
