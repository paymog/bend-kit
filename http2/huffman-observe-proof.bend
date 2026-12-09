import Base
import ./huffman.bend as Huff
import ./huffman-stream-proof.bend as Stream
import ./huffman-decode-proof.bend as Decode
import ./huffman-byte-bits.bend as ByteBits
import ./huffman-word-proof.bend as WordBits
import ./huffman-pad-proof.bend as Pad
import ./huffman-prefix-proof.bend as Prefix
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The observable buffer prefix followed by all pending bits.
def observed(+n: U32, +t: Tree.Tree<U32>, +i: U32, +used: Nat, +v: U32, +rest: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, Decode.unpack(Model.take_s(U32.to_nat(i), Wire.text(n, t))), Stream.emit(used, v, rest))

def Written(-buf: Bytes.Bytes, +n: U32, +bits: List<&2, U32>) -> Type:
  &t: Tree.Tree<U32> -> {buf == Head.buf(n, t) : Bytes.Bytes} &
    (Wire.Canon(n, t) & {Decode.unpack(Wire.text(n, t)) == bits : List<&2, U32>})

def rewrite(-a: Bytes.Bytes, -b: Bytes.Bytes, +n: U32, +old: List<&2, U32>, +new: List<&2, U32>,
    run_eq: {a == b : Bytes.Bytes}, bits_eq: {old == new : List<&2, U32>}, proof: Written(b, n, new)) -> Written(a, n, old):
  %Equal.sym(Bytes.Bytes, a, b, run_eq) : Written(_, n, old)
  %Equal.sym(List<&2, U32>, old, new, bits_eq) : Written(b, n, _)
  proof

def step(+v: U32, +b: U32) -> U32:
  U32.or(U32.shln(v, 1n), b)

def IsBit(+b: U32) -> Type:
  &flag: Bool -> {b == WordBits.number(flag) : U32}

def push(+used: Nat, +v: U32, +b: U32, +rest: List<&2, U32>, h: MNat.le(used, 31n), bit: IsBit(b)) ->
    {Stream.emit(1n+used, step(v, b), rest) == Stream.emit(used, v, Con{b, rest}) : List<&2, U32>}:
  (+flag, e) = bit
  %Equal.sym(U32, b, WordBits.number(flag), e) :
    {Stream.emit(1n+used, step(v, _), rest) == Stream.emit(used, v, Con{_, rest}) : List<&2, U32>}
  WordBits.push(used, v, flag, rest, h)

def partial(+n: U32, +t: Tree.Tree<U32>, +i: U32, +used: Nat, +v: U32, +b: U32, +rest: List<&2, U32>, bit: IsBit(b), h: MNat.le(used, 31n)) ->
    {observed(n, t, i, used, v, Con{b, rest}) == observed(n, t, i, 1n+used, step(v, b), rest) : List<&2, U32>}:
  +prefix = Decode.unpack(Model.take_s(U32.to_nat(i), Wire.text(n, t)))
  %push(used, v, b, rest, h, bit) : {List.append(&2, U32, prefix, _) == List.append(&2, U32, prefix, Stream.emit(1n+used, step(v, b), rest)) : List<&2, U32>}
  {==}

def saved(+before: String, +after: String, +byte: U32, +rest: List<&2, U32>, +bits: List<&2, U32>,
    e: {after == before ++ SCon{Chr{Bytes.b8(byte)}, SNil{}} : String},
    be: {Stream.emit(8n, byte, rest) == bits : List<&2, U32>}) ->
    {List.append(&2, U32, Decode.unpack(before), bits) == List.append(&2, U32, Decode.unpack(after), rest) : List<&2, U32>}:
  +prefix = Decode.unpack(before)
  %be : {List.append(&2, U32, prefix, _) == List.append(&2, U32, Decode.unpack(after), rest) : List<&2, U32>}
  %Equal.sym(String, after, before ++ SCon{Chr{Bytes.b8(byte)}, SNil{}}, e) :
    {List.append(&2, U32, prefix, Stream.emit(8n, byte, rest)) == List.append(&2, U32, Decode.unpack(_), rest) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, List.append(&2, U32, Decode.unpack(before ++ SCon{Chr{Bytes.b8(byte)}, SNil{}}), rest),
      List.append(&2, U32, prefix, Stream.emit(8n, Bytes.b8(byte), rest)), Prefix.extend_bits(before, Bytes.b8(byte), rest)) :
    {List.append(&2, U32, prefix, Stream.emit(8n, byte, rest)) == _ : List<&2, U32>}
  %ByteBits.masked(8n, byte, rest, {==}) :
    {List.append(&2, U32, prefix, _) == List.append(&2, U32, prefix, Stream.emit(8n, Bytes.b8(byte), rest)) : List<&2, U32>}
  {==}
