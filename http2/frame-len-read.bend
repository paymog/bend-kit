# The three big-endian length bytes rebuild the length when its top byte is zero.
import Base
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import ../runner/codec-proof.bend as Codec
import ./frame-len-proof.bend as Len
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
def shln0() -> {U32.shln(0, 8n) == 0 : U32}:
  {==}

def peel_zero(+v: U32, z: {U32.shrn(v, 8n) == 0 : U32}) -> {Bytes.b8(v) == v : U32}:
  %Codec.read.peel(v) : {Bytes.b8(v) == _ : U32}
  %Equal.sym(U32, U32.shrn(v, 8n), 0, z) : {Bytes.b8(v) == U32.or(U32.shln(_, 8n), Bytes.b8(v)) : U32}
  %Equal.sym(U32, U32.shln(0, 8n), 0, shln0()) : {Bytes.b8(v) == U32.or(_, Bytes.b8(v)) : U32}
  %Equal.sym(U32, U32.or(0, Bytes.b8(v)), Bytes.b8(v), Field.u32_zero_or(Bytes.b8(v))) : {Bytes.b8(v) == _ : U32}
  {==}

def mid_zero(+v: U32, z: {U32.shrn(v, 24n) == 0 : U32}) -> {U32.shrn(U32.shrn(v, 16n), 8n) == 0 : U32}:
  %Packed.shrn_add(v, 16n, 8n) : {_ == 0 : U32}
  z

def hi_byte(+v: U32, z: {U32.shrn(v, 24n) == 0 : U32}) -> {Bytes.b8(U32.shrn(v, 16n)) == U32.shrn(v, 16n) : U32}:
  peel_zero(U32.shrn(v, 16n), mid_zero(v, z))

def join2(+hi: U32, +lo: U32) -> U32:
  U32.or(U32.shln(hi, 8n), lo)

def join3(+a: U32, +b: U32, +c: U32) -> U32:
  join2(join2(a, b), c)

def mid_back(+v: U32, z: {U32.shrn(v, 24n) == 0 : U32}) ->
    {join2(Bytes.b8(U32.shrn(v, 16n)), Bytes.b8(U32.shrn(v, 8n))) == U32.shrn(v, 8n) : U32}:
  %Equal.sym(U32, Bytes.b8(U32.shrn(v, 16n)), U32.shrn(v, 16n), hi_byte(v, z)) : {join2(_, Bytes.b8(U32.shrn(v, 8n))) == U32.shrn(v, 8n) : U32}
  Codec.read.peel(U32.shrn(v, 8n))

def len_back(+v: U32, z: {U32.shrn(v, 24n) == 0 : U32}) ->
    {join3(Bytes.b8(U32.shrn(v, 16n)), Bytes.b8(U32.shrn(v, 8n)), Bytes.b8(v)) == v : U32}:
  %Equal.sym(U32, join2(Bytes.b8(U32.shrn(v, 16n)), Bytes.b8(U32.shrn(v, 8n))), U32.shrn(v, 8n), mid_back(v, z)) : {join2(_, Bytes.b8(v)) == v : U32}
  Codec.read.peel(v)

def len_bytes(+v: U32, h: {U32.is_gt(v, 16777215) == False{} : Bool}) ->
    {join3(Bytes.b8(U32.shrn(v, 16n)), Bytes.b8(U32.shrn(v, 8n)), Bytes.b8(v)) == v : U32}:
  len_back(v, Len.shr24_zero(v, h))
