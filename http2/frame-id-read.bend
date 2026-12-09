# Four big-endian header bytes rebuild any stream id.
import Base
import ../bits/field-proof.bend as Field
import ../runner/codec-proof.bend as Codec
import ./frame-id-ugo.bend as Ugo
import ./frame-len-read.bend as Read
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def wrap(+x: U32, +a: U32, +b: U32, +c: U32, +d: U32) -> U32:
  U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(x, a), 8n), b), 8n), c), 8n), d)

def nest(+a: U32, +b: U32, +c: U32, +d: U32) -> {Ugo.join4(a, b, c, d) == wrap(0, a, b, c, d) : U32}:
  Equal.cong(U32, U32, x => wrap(x, a, b, c, d), U32.shln(0, 8n), 0, Read.shln0())

def bytes(+v: U32) ->
    {U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(0, Bytes.b8(U32.shrn(v, 24n))), 8n), Bytes.b8(U32.shrn(v, 16n))), 8n), Bytes.b8(U32.shrn(v, 8n))), 8n), Bytes.b8(v)) == v : U32}:
  +v1 = U32.shrn(v, 8n)
  +v2 = U32.shrn(v, 16n)
  +v3 = U32.shrn(v, 24n)
  +b3 = Bytes.b8(v3)
  +h : {U32.or(0, b3) == v3 : U32} = (
    %Field.shrn_shrn_zero(24n, 8n, v, {==}) : {U32.or(U32.shln(_, 8n), Bytes.b8(v3)) == v3 : U32}
    Codec.read.peel(v3))
  %Equal.sym(U32, U32.or(0, b3), v3, h) :
    {U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(_, 8n), Bytes.b8(v2)), 8n), Bytes.b8(v1)), 8n), Bytes.b8(v)) == v : U32}
  %Equal.sym(U32, U32.or(U32.shln(v3, 8n), Bytes.b8(v2)), v2, Codec.read.peel(v2)) :
    {U32.or(U32.shln(U32.or(U32.shln(_, 8n), Bytes.b8(v1)), 8n), Bytes.b8(v)) == v : U32}
  %Equal.sym(U32, U32.or(U32.shln(v2, 8n), Bytes.b8(v1)), v1, Codec.read.peel(v1)) :
    {U32.or(U32.shln(_, 8n), Bytes.b8(v)) == v : U32}
  Codec.read.peel(v)

def id_back(+v: U32) ->
    {Ugo.join4(Bytes.b8(U32.shrn(v, 24n)), Bytes.b8(U32.shrn(v, 16n)), Bytes.b8(U32.shrn(v, 8n)), Bytes.b8(v)) == v : U32}:
  %Equal.sym(U32,
    Ugo.join4(Bytes.b8(U32.shrn(v, 24n)), Bytes.b8(U32.shrn(v, 16n)), Bytes.b8(U32.shrn(v, 8n)), Bytes.b8(v)),
    wrap(0, Bytes.b8(U32.shrn(v, 24n)), Bytes.b8(U32.shrn(v, 16n)), Bytes.b8(U32.shrn(v, 8n)), Bytes.b8(v)),
    nest(Bytes.b8(U32.shrn(v, 24n)), Bytes.b8(U32.shrn(v, 16n)), Bytes.b8(U32.shrn(v, 8n)), Bytes.b8(v))) :
    {_ == v : U32}
  bytes(v)
