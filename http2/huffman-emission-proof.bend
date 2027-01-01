import Base
import ./huffman.bend as Huff
import ./huffman-word-proof.bend as WordBits
import ./huffman-stream-proof.bend as Stream
import ./huffman-pad-proof.bend as Pad
import ./huffman-observe-proof.bend as Obs
import ./huffman-encode-loop.bend as Loop
import ./huffman-prefix-proof.bend as Prefix
import bend-mathlib@0.8.0.0/nat.bend as MNat

def is_bit(v: U32, +p: Nat) -> Obs.IsBit(Stream.bit(v, p)):
  match v:
    case U32{+w}:
      (WordBits.at(p, 32n, w), WordBits.bit(U32{w}, p))

def emit(n: Nat, +v: U32, +tail: List<&2, U32>, h: Loop.BitList(tail)) -> Loop.BitList(Stream.emit(n, v, tail)):
  match n:
    case 0n: h
    case 1n+ +p: (is_bit(v, p), emit(p, v, tail, h))

def code(c: Huff.Code, +tail: List<&2, U32>, h: Loop.BitList(tail)) -> Loop.BitList(Stream.emit_code(c, tail)):
  match c:
    case Huff.Code{v, n}: emit(U32.to_nat(n), v, tail, h)

def codes(s: String) -> Loop.BitList(Stream.codes(s, Nil{})):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{c}, +t}: code(Huff.code(c), Stream.codes(t, Nil{}), codes(t))

def padding(p: Nat, h: MNat.lt(p, 8n)) -> {Pad.ones(p, Nil{}) == Stream.emit(p, 127, Nil{}) : List<&2, U32>}:
  match p:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n+j: Empty.absurd({Pad.ones(8n+j, Nil{}) == Stream.emit(8n+j, 127, Nil{}) : List<&2, U32>}, MNat.lt_zero(j)(h))

def append_code(c: Huff.Code, +xs: List<&2, U32>, +ys: List<&2, U32>) ->
    {List.append(&2, U32, Stream.emit_code(c, xs), ys) == Stream.emit_code(c, List.append(&2, U32, xs, ys)) : List<&2, U32>}:
  match c:
    case Huff.Code{+v, +width}:
      +n = U32.to_nat(width)
      Equal.sym(List<&2, U32>, Stream.emit(n, v, List.append(&2, U32, xs, ys)), List.append(&2, U32, Stream.emit(n, v, xs), ys),
        Prefix.emit_append(n, v, xs, ys))

def append(s: String, +suffix: List<&2, U32>) ->
    {List.append(&2, U32, Stream.codes(s, Nil{}), suffix) == Stream.codes(s, suffix) : List<&2, U32>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      +w = Huff.code(c)
      +xs = Stream.codes(t, Nil{})
      %Equal.sym(List<&2, U32>, List.append(&2, U32, Stream.emit_code(w, xs), suffix), Stream.emit_code(w, List.append(&2, U32, xs, suffix)), append_code(w, xs, suffix)) :
        {_ == Stream.emit_code(w, Stream.codes(t, suffix)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, bs => Stream.emit_code(w, bs), List.append(&2, U32, xs, suffix), Stream.codes(t, suffix), append(t, suffix))
