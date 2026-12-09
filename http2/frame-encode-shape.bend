# encode.header is the nine header bytes. U32 arguments, so the equality computes.
import Base
import ./http2.bend as H
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def header(+len: U32, +kind: U32, +flags: U32, +stream: U32) ->
    {H.encode.header(len, kind, flags, stream) ==
      Bytes.set.u32be(Bytes.set(Bytes.set(Bytes.put(Bytes.new((len + 9 : U32)), 0, 3, True{}, len), 3, kind), 4, flags), 5, stream) : Bytes.Bytes}:
  {==}
