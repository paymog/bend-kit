import Base
import ./huffman.bend as Huff
import ./huffman-stream-proof.bend as Stream
import ./huffman-pad-proof.bend as Pad
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as Field
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# A proof-only spelling of the shipped writer with its input flattened.
def fill(xs: List<&2, U32>, st: Huff.Builder) -> Huff.Builder:
  match xs:
    case Nil{}:
      st
    case Con{b, rest}:
      fill(rest, Huff.emit.bit(b, st))

def chunk(n: Nat, +v: U32, +rest: List<&2, U32>, -st: Huff.Builder) ->
    {fill(Stream.emit(n, v, rest), st) == fill(rest, Huff.emit.bits(n, v, st)) : Huff.Builder}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      chunk(p, v, rest, Huff.emit.bit(Stream.bit(v, p), st))

def code(c: Huff.Code, +rest: List<&2, U32>, -st: Huff.Builder) ->
    {fill(Stream.emit_code(c, rest), st) == fill(rest, Huff.emit.code(c, st)) : Huff.Builder}:
  match c:
    case Huff.Code{v, n}:
      chunk(U32.to_nat(n), v, rest, st)

def blocks(s: String, +rest: List<&2, U32>, -st: Huff.Builder) ->
    {fill(Stream.codes(s, rest), st) == fill(rest, Huff.encode.go(s, st)) : Huff.Builder}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, +t}:
      +word = Huff.code(c)
      +tail = Stream.codes(t, rest)
      %Equal.sym(Huff.Builder, fill(Stream.emit_code(word, tail), st), fill(tail, Huff.emit.code(word, st)), code(word, tail, st)) :
        {_ == fill(rest, Huff.encode.go(t, Huff.emit.code(word, st))) : Huff.Builder}
      blocks(t, rest, Huff.emit.code(word, st))

def output(st: Huff.Builder) -> Bytes.Bytes:
  Huff.Builder{b, _, _, _} = st
  b

def padding_word(+v: U32, +p: U32) ->
    {U32.or(U32.shln(v, U32.to_nat(p)), Bits.mask(p)) == Pad.padded(U32.to_nat(p), v) : U32}:
  %Equal.sym(U32, Bits.mask(p), U32{Field.low_mask(32n, U32.to_nat(p))}, Field.mask_word(p)) :
    {U32.or(U32.shln(v, U32.to_nat(p)), _) == Pad.padded(U32.to_nat(p), v) : U32}
  {==}
