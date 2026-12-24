import Base
import ./bytes.bend as Bytes
import ./buffer-contract.bend as Contract
import bend-kit-int@0.3.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas

def of(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def str(b: Bytes.Bytes) -> String:
  Bytes.to_string(b)

def val(r: Bytes.Bytes & Maybe<&2, U32>) -> Maybe<&2, U32>:
  (b, x) = r
  x

def right(r: Bytes.Bytes & Bytes.Bytes) -> String:
  Contract.right(r)

def rightb(r: Bytes.Bytes & Bytes.Bytes) -> Bytes.Bytes:
  Bytes.snd(r)

def Octets(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{c}, tail}:
      {U32.is_lt(c, 256) == True{} : Bool} & Octets(tail)

def total(xs: List<&1, Bytes.Bytes>) -> Nat:
  Contract.total(xs)

def cat(xs: List<&1, Bytes.Bytes>) -> String:
  Contract.cat(xs)

def all_canonical(xs: List<&1, Bytes.Bytes>) -> Type:
  Contract.all_canonical(xs)

# Every representable octet string survives packing and unpacking.
law string_roundtrip:
  for +s: String
  for octets: Octets(s)
  for +limit: Nat
  for bound: MNat.lt(Nat.add(String.length(s), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {str(of(s)) == s : String}

# Every canonical buffer is rebuilt exactly from its own byte string.
law string_roundtrip_reverse:
  for +len: U32
  for buf: Array<U32>
  for valid: {Bytes.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {of(str(Bytes.Bytes{len, buf})) == Bytes.Bytes{len, buf} : Bytes.Bytes}

law canonical_from_string:
  for +s: String
  for +limit: Nat
  for bound: MNat.lt(Nat.add(String.length(s), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.canonical(of(s)) == True{} : Bool}

# set keeps a canonical buffer canonical, whatever the index and value.
law canonical_set:
  for +len: U32
  for buf: Array<U32>
  for +i: U32
  for +v: U32
  for valid: {Bytes.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.canonical(Bytes.set(Bytes.Bytes{len, buf}, i, v)) == True{} : Bool}

# put (set.u16be/le, set.u32be/le) keeps a canonical buffer canonical, whatever the index, width, order and value.
law canonical_put:
  for +len: U32
  for buf: Array<U32>
  for +i: U32
  for +n: U32
  for +be: Bool
  for +v: U32
  for valid: {Bytes.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.canonical(Bytes.put(Bytes.Bytes{len, buf}, i, n, be, v)) == True{} : Bool}

# put64 (set.u64be/le) keeps a canonical buffer canonical.
law canonical_put64:
  for +len: U32
  for buf: Array<U32>
  for +i: U32
  for +be: Bool
  for +v: Int.U64
  for valid: {Bytes.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.canonical(Bytes.put64(Bytes.Bytes{len, buf}, i, be, v)) == True{} : Bool}

# u32.show makes canonical buffers.
law canonical_u32_show:
  for +n: U32
  {Bytes.canonical(Bytes.u32.show(n)) == True{} : Bool}

def canon_or_none(m: Maybe<&1, Bytes.Bytes>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{b}:
      Bytes.canonical(b)

# from_hex answers None or a canonical buffer.
law canonical_from_hex:
  for +s: String
  for +limit: Nat
  for bound: MNat.lt(Nat.add(String.length(s), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {canon_or_none(Bytes.from_hex(s)) == True{} : Bool}

# Every canonical buffer decodes back from its hex, while the hex length fits a U32.
law hex_roundtrip:
  for +len: U32
  for buf: Array<U32>
  for valid: {Bytes.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(Nat.mul(U32.to_nat(len), 2n), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.from_hex(Bytes.to_hex(Bytes.Bytes{len, buf})) == Some{Bytes.Bytes{len, buf}} : Maybe<&1, Bytes.Bytes>}

# from_base64 answers None or a canonical buffer.
law canonical_from_base64:
  for +s: String
  for +limit: Nat
  for bound: MNat.lt(Nat.add(String.length(s), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {canon_or_none(Bytes.from_base64(s)) == True{} : Bool}

# Every canonical buffer decodes back from its base64, while the base64 length, 4 * ceil(len / 3), fits a U32.
law base64_roundtrip:
  for +len: U32
  for buf: Array<U32>
  for valid: {Bytes.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.from_base64(Bytes.to_base64(Bytes.Bytes{len, buf})) == Some{Bytes.Bytes{len, buf}} : Maybe<&1, Bytes.Bytes>}

# slice hands back the window String.take(String.drop(s, start), n) of a canonical buffer's bytes s.
law slice_model:
  for +len: U32
  for buf: Array<U32>
  for +start: U32
  for +n: U32
  for valid: {Bytes.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {right(Bytes.slice(Bytes.Bytes{len, buf}, start, n)) == String.take(String.drop(str(Bytes.Bytes{len, buf}), U32.to_nat(start)), U32.to_nat(n)) : String}

law slice_canonical:
  for +len: U32
  for buf: Array<U32>
  for +start: U32
  for +n: U32
  for valid: {Bytes.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.canonical(rightb(Bytes.slice(Bytes.Bytes{len, buf}, start, n))) == True{} : Bool}

# append's bytes are the left bytes then the right bytes, and the result is canonical.
law append_model:
  for +la: U32
  for ba: Array<U32>
  for +lb: U32
  for bb: Array<U32>
  for va: {Bytes.canonical(Bytes.Bytes{la, ba}) == True{} : Bool}
  for vb: {Bytes.canonical(Bytes.Bytes{lb, bb}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {str(Bytes.append(Bytes.Bytes{la, ba}, Bytes.Bytes{lb, bb})) == str(Bytes.Bytes{la, ba}) ++ str(Bytes.Bytes{lb, bb}) : String}

law append_canonical:
  for +la: U32
  for ba: Array<U32>
  for +lb: U32
  for bb: Array<U32>
  for va: {Bytes.canonical(Bytes.Bytes{la, ba}) == True{} : Bool}
  for vb: {Bytes.canonical(Bytes.Bytes{lb, bb}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.canonical(Bytes.append(Bytes.Bytes{la, ba}, Bytes.Bytes{lb, bb})) == True{} : Bool}

# concat's bytes are the pieces' bytes in order, and the result is canonical.
law concat_model:
  for xs: List<&1, Bytes.Bytes>
  for valid: all_canonical(xs)
  for +limit: Nat
  for bound: MNat.lt(Nat.add(total(xs), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {str(Bytes.concat(xs)) == cat(xs) : String}

law concat_canonical:
  for xs: List<&1, Bytes.Bytes>
  for valid: all_canonical(xs)
  for +limit: Nat
  for bound: MNat.lt(Nat.add(total(xs), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.canonical(Bytes.concat(xs)) == True{} : Bool}

# clone hands back two buffers equal to its input, canonical or not.
law clone_copies:
  for +len: U32
  for buf: Array<U32>
  {Bytes.clone(Bytes.Bytes{len, buf}) == (Bytes.Bytes{len, buf}, Bytes.Bytes{len, buf}) : Bytes.Bytes & Bytes.Bytes}

# Reads observe the masked value written at the same in-range index.
law get_set_same:
  for +len: U32
  for buf: Array<U32>
  for +i: U32
  for +v: U32
  for inside: {U32.is_lt(i, len) == True{} : Bool}
  {val(Bytes.get(Bytes.set(Bytes.Bytes{len, buf}, i, v), i)) == Some{Bytes.b8(v)} : Maybe<&2, U32>}

# Reads at a different index are unchanged, including out-of-bounds reads.
law get_set_other:
  for +len: U32
  for buf: Array<U32>
  for +i: U32
  for +j: U32
  for +v: U32
  for valid: {Bytes.canonical(Bytes.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  for distinct: {i != j : U32}
  {val(Bytes.get(Bytes.set(Bytes.Bytes{len, buf}, i, v), j)) == val(Bytes.get(Bytes.Bytes{len, buf}, j)) : Maybe<&2, U32>}

law canonical_new:
  for +n: U32
  for fits: {U32.is_le(n, 4294967292) == True{} : Bool}
  {Bytes.canonical(Bytes.new(n)) == True{} : Bool}

law u32_roundtrip_all:
  for +n: U32
  {Maybe.map(&2, U32, Nat, U32.to_nat, Bytes.u32.read(Bytes.u32.show(n))) == Some{U32.to_nat(n)} : Maybe<&2, Nat>}

law canonical_append:
  for +a: String
  for +b: String
  for oa: Octets(a)
  for ob: Octets(b)
  for +limit: Nat
  for hn: MNat.lt(Nat.add(Nat.add(String.length(a), String.length(b)), 3n), limit)
  for hu: MNat.le(limit, Lemmas.pow2(32n))
  {str(Bytes.append(of(a), of(b))) == a ++ b : String}
