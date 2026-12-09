# An empty field list round-trips for either string encoding.
import Base
import ./hpack.bend as Hp
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def unwrap(m: Maybe<&1, Hp.State & Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case Some{(_, b)}:
      b
    case None{}:
      Bytes.new(0)

def round(+huff: Bool) -> {Hp.decode(unwrap(Hp.encode(Nil{}, huff, Hp.new(4096))), Hp.new(4096)) ==
    Some{(Hp.new(4096), Nil{})} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  match huff:
    case False{}:
      {==}
    case True{}:
      {==}
