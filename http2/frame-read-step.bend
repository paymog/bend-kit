# Parsing a header is the size check on the four fields it reads. The reads are passed in.
import Base
import ./http2.bend as H
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def dispatched(+max: U32, b: Bytes.Bytes, +len: U32, +kind: U32, +flags: U32, +stream: U32,
    len_eq: {Bytes.uint(b, 0, 3, True{}) == (b, Some{len}) : Bytes.Bytes & Maybe<&2, U32>},
    kind_eq: {Bytes.get(b, 3) == (b, Some{kind}) : Bytes.Bytes & Maybe<&2, U32>},
    flags_eq: {Bytes.get(b, 4) == (b, Some{flags}) : Bytes.Bytes & Maybe<&2, U32>},
    id_eq: {Bytes.uint(b, 5, 4, True{}) == (b, Some{stream}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {H.parse.header(max, b) ==
      H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b) : H.Decode}:
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.uint(b, 0, 3, True{}), (b, Some{len}), len_eq) :
    {H.with_number(H.Decode, _, b => len => H.with_number(H.Decode, Bytes.get(b, 3), b => kind => H.with_number(H.Decode, Bytes.get(b, 4), b => flags =>
      H.with_number(H.Decode, Bytes.uint(b, 5, 4, True{}), b => stream => H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b))))) ==
      H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b) : H.Decode}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get(b, 3), (b, Some{kind}), kind_eq) :
    {H.with_number(H.Decode, _, b => kind => H.with_number(H.Decode, Bytes.get(b, 4), b => flags =>
      H.with_number(H.Decode, Bytes.uint(b, 5, 4, True{}), b => stream => H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b)))) ==
      H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b) : H.Decode}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get(b, 4), (b, Some{flags}), flags_eq) :
    {H.with_number(H.Decode, _, b => flags =>
      H.with_number(H.Decode, Bytes.uint(b, 5, 4, True{}), b => stream => H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b))) ==
      H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b) : H.Decode}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.uint(b, 5, 4, True{}), (b, Some{stream}), id_eq) :
    {H.with_number(H.Decode, _, b => stream => H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b)) ==
      H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b) : H.Decode}
  {==}
