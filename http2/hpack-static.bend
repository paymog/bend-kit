# One static indexed field encodes and decodes to itself.
import Base
import ./hpack.bend as Hp
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def unwrap(m: Maybe<&1, Hp.State & Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case Some{(_, b)}:
      b
    case None{}:
      Bytes.new(0)

def round() -> {Hp.decode(unwrap(Hp.encode([Hp.Field{":method", "GET", 0}], False{}, Hp.new(4096))), Hp.new(4096)) ==
    Some{(Hp.new(4096), [Hp.Field{":method", "GET", 0}])} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  {==}
