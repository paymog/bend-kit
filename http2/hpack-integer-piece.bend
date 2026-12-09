import Base
import ./hpack.bend as Hp
import ./hpack-integer-octets.bend as Octet
import ./hpack-integer-wire.bend as Int
import ./hpack-literal-proof.bend as Literal
import ./hpack-payload-proof.bend as Payload
import ./huffman-stream-proof.bend as Stream
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Piece(-b: Bytes.Bytes, +text: String) -> Type:
  &n: U32 -> &t: Tree.Tree<U32> -> {b == Head.buf(n, t) : Bytes.Bytes} &
    (Wire.Canon(n, t) & {Wire.text(n, t) == text : String})

def result(+s: String, +n: U32, +t: Tree.Tree<U32>,
    +emitted: {Bytes.from_string(s) == Head.buf(n, t) : Bytes.Bytes},
    canonical: Wire.Canon(n, t), observed: {Bytes.to_string(Bytes.from_string(s)) == s : String}) -> Piece(Bytes.from_string(s), s):
  (n, (t, (emitted, (canonical, (%emitted : {Bytes.to_string(_) == s : String}; observed)))))

def observe(+s: String, +limit: Nat, bound: MNat.lt(Nat.add(String.length(s), 3n), limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    octets: Stream.Octets(s)) -> {Bytes.to_string(Bytes.from_string(s)) == s : String}:
  Equal.trans(String, Bytes.to_string(Bytes.from_string(s)), Packed.mask(s), s,
    Literal.raw.masked(s, Literal.raw.packed(s), Packed.canonical_roundtrip(s, limit, bound, width)), Literal.raw.mask(s, octets))

def from(+s: String, +limit: Nat, +bound: MNat.lt(Nat.add(String.length(s), 3n), limit), +width: MNat.le(limit, Lemmas.pow2(32n)),
    octets: Stream.Octets(s)) -> Piece(Bytes.from_string(s), s):
  result(s, Local.count(s, 0), Packed.from_string(s), Hub.from_string.tree(s),
    Payload.raw.canonical(s, limit, bound, width, Packed.from_bridge(s)), observe(s, limit, bound, width, octets))

def integer(+small: Bool, +prefix: U32, +mask: U32, +value: U32, +limit: Nat,
    p: {U32.is_lt(prefix, 256) == True{} : Bool}, m: {U32.is_lt(mask, 256) == True{} : Bool},
    short: {U32.is_lt(value, mask) == small : Bool},
    bound: MNat.lt(Nat.add(String.length(Int.text(small, prefix, mask, value)), 3n), limit), width: MNat.le(limit, Lemmas.pow2(32n))) ->
    Piece(Hp.integer.encoded(small, prefix, mask, value), Int.text(small, prefix, mask, value)):
  +s = Int.text(small, prefix, mask, value)
  %Equal.sym(Bytes.Bytes, Hp.integer.encoded(small, prefix, mask, value), Bytes.from_string(s), Int.packed(small, prefix, mask, value)) : Piece(_, s)
  from(s, limit, bound, width, Octet.integer(small, prefix, mask, value, p, m, short))
