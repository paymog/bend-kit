import Base
import ./huffman-stream-proof.bend as Stream
import ./huffman-word-proof.bend as WordBits
import ../bits/field-proof.bend as Field
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The Bytes writer masks its input, but the low eight bits are unchanged.
def at_low(n: Nat, k: Nat, d: Nat, +w: Word(d), h: MNat.lt(n, k)) ->
    {WordBits.at(n, d, Field.low(d, k, w)) == WordBits.at(n, d, w) : Bool}:
  match n k d w:
    case i 0n m v:
      Empty.absurd({WordBits.at(i, m, Field.low(m, 0n, v)) == WordBits.at(i, m, v) : Bool}, MNat.lt_zero(i)(h))
    case 0n 1n+p 0n WNil{}:
      {==}
    case 1n+r 1n+p 0n WNil{}:
      {==}
    case 0n 1n+p 1n+q WCon{_, _}:
      {==}
    case 1n+r 1n+p 1n+q WCon{_, tail}:
      at_low(r, p, q, tail, h)

def masked_bit(+w: Word(32n), +n: Nat, h: MNat.lt(n, 8n)) ->
    {Stream.bit(Bytes.b8(U32{w}), n) == Stream.bit(U32{w}, n) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, w, Field.low_mask(32n, 8n)), Field.low(32n, 8n, w), Field.and_low_mask(32n, 8n, w)) :
    {Stream.bit(U32{_}, n) == Stream.bit(U32{w}, n) : U32}
  +v : U32 = U32{Field.low(32n, 8n, w)}
  %Equal.sym(U32, Stream.bit(v, n), WordBits.number(WordBits.at(n, 32n, Field.low(32n, 8n, w))), WordBits.bit(v, n)) :
    {_ == Stream.bit(U32{w}, n) : U32}
  %Equal.sym(U32, Stream.bit(U32{w}, n), WordBits.number(WordBits.at(n, 32n, w)), WordBits.bit(U32{w}, n)) :
    {WordBits.number(WordBits.at(n, 32n, Field.low(32n, 8n, w))) == _ : U32}
  Equal.cong(Bool, U32, WordBits.number, WordBits.at(n, 32n, Field.low(32n, 8n, w)), WordBits.at(n, 32n, w), at_low(n, 8n, 32n, w, h))

def masked(n: Nat, +v: U32, +tail: List<&2, U32>, h: MNat.le(n, 8n)) ->
    {Stream.emit(n, Bytes.b8(v), tail) == Stream.emit(n, v, tail) : List<&2, U32>}:
  match n v:
    case 0n _:
      {==}
    case 1n+ +p U32{+w}:
      +lt = MNat.lt_of_succ_le(p, 8n, h)
      %masked_bit(w, p, lt) :
        {Con{Stream.bit(Bytes.b8(U32{w}), p), Stream.emit(p, Bytes.b8(U32{w}), tail)} == Con{_, Stream.emit(p, U32{w}, tail)} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{Stream.bit(Bytes.b8(U32{w}), p), xs},
        Stream.emit(p, Bytes.b8(U32{w}), tail), Stream.emit(p, U32{w}, tail), masked(p, U32{w}, tail, MNat.le_of_lt(p, 8n, lt)))

def push(+n: Nat, +x: U32, +code: U32, +p: Nat, +rest: List<&2, U32>, h: MNat.le(n, 31n)) ->
    {Stream.emit(1n+n, U32.or(U32.shln(x, 1n), Stream.bit(code, p)), rest) == Stream.emit(n, x, Con{Stream.bit(code, p), rest}) : List<&2, U32>}:
  match code:
    case U32{+w}:
      %Equal.sym(U32, Stream.bit(U32{w}, p), WordBits.number(WordBits.at(p, 32n, w)), WordBits.bit(U32{w}, p)) :
        {Stream.emit(1n+n, U32.or(U32.shln(x, 1n), _), rest) == Stream.emit(n, x, Con{_, rest}) : List<&2, U32>}
      WordBits.push(n, x, WordBits.at(p, 32n, w), rest, h)
