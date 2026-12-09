# A length that is not above the peer maximum skips the size error.
import Base
import ./http2.bend as H
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def sized(+max: U32, +len: U32, +kind: U32, +flags: U32, +stream: U32, b: Bytes.Bytes,
    small: {U32.is_gt(len, max) == False{} : Bool}) ->
    {H.parse.size(U32.is_gt(len, max), max, len, kind, flags, stream, b) ==
      H.parse.size(False{}, max, len, kind, flags, stream, b) : H.Decode}:
  %Equal.sym(Bool, U32.is_gt(len, max), False{}, small) : {H.parse.size(_, max, len, kind, flags, stream, b) == H.parse.size(False{}, max, len, kind, flags, stream, b) : H.Decode}
  {==}

def full(+max: U32, +len: U32, +kind: U32, +flags: U32, +stream: U32, +n: U32, buf: Array<U32>,
    enough: {U32.is_le(len, (n - 9 : U32)) == True{} : Bool}) ->
    {H.parse.full(U32.is_le(len, (n - 9 : U32)), max, len, kind, flags, stream, Bytes.Bytes{n, buf}) ==
      H.parse.full(True{}, max, len, kind, flags, stream, Bytes.Bytes{n, buf}) : H.Decode}:
  %Equal.sym(Bool, U32.is_le(len, (n - 9 : U32)), True{}, enough) :
    {H.parse.full(_, max, len, kind, flags, stream, Bytes.Bytes{n, buf}) ==
      H.parse.full(True{}, max, len, kind, flags, stream, Bytes.Bytes{n, buf}) : H.Decode}
  {==}

def payload(+max: U32, +len: U32, +kind: U32, +flags: U32, +stream: U32, +n: U32, buf: Array<U32>) ->
    {H.parse.full(True{}, max, len, kind, flags, stream, Bytes.Bytes{n, buf}) ==
      H.parse.payload(max, len, kind, flags, stream, Bytes.Bytes{n, buf}) : H.Decode}:
  {==}

def ready(+max: U32, +len: U32, +kind: U32, +flags: U32, +stream: U32, +n: U32, buf: Array<U32>,
    unmasked: {U32.and(stream, 2147483647) == stream : U32},
    small: {U32.is_gt(len, max) == False{} : Bool},
    enough: {U32.is_le(len, (n - 9 : U32)) == True{} : Bool}) ->
    {H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), Bytes.Bytes{n, buf}) ==
      H.parse.payload(max, len, kind, flags, stream, Bytes.Bytes{n, buf}) : H.Decode}:
  %Equal.sym(U32, U32.and(stream, 2147483647), stream, unmasked) :
    {H.parse.size(U32.is_gt(len, max), max, len, kind, flags, _, Bytes.Bytes{n, buf}) ==
      H.parse.payload(max, len, kind, flags, stream, Bytes.Bytes{n, buf}) : H.Decode}
  %Equal.sym(Bool, U32.is_gt(len, max), False{}, small) :
    {H.parse.size(_, max, len, kind, flags, stream, Bytes.Bytes{n, buf}) ==
      H.parse.payload(max, len, kind, flags, stream, Bytes.Bytes{n, buf}) : H.Decode}
  full(max, len, kind, flags, stream, n, buf, enough)
