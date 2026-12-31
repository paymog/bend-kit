import Base
import ./bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./LAWS.bend as Laws
import ./roundtrip-proof.bend as DecimalProof
import ./copy-proof.bend as CopyProof
import ./append-proof.bend as AppendProof
import ./word-proof.bend as WordProof

import ./canonical-proof.bend as Canonical
import ./access-proof.bend as Access
import ./reverse-proof.bend as Reverse
import ./ops-proof.bend as Ops
import ./buffer-proof.bend as Buffer
import ./put-proof.bend as Put
import ./hex-proof.bend as Hex
import ./b64-proof.bend as B64
import ./b64rt-proof.bend as B64rt
import ./search-proof.bend as Search
import ./search-prefix-proof.bend as SearchPrefix
import ../regex/byte-mask-proof.bend as Mask
import ../regex/lead-bit-proof.bend as Bit

# A matching octet marks its lane even if a lower lane borrowed.
def find_mark(+l: Mask.Lane, +w: U32, +c: U32,
    hit: {Bytes.b8(U32.shrn(w, Mask.lane.shift(l))) == c : U32}) ->
    Mask.Marked(l, Bytes.find.mask(U32.xor(w, U32.mul(c, 16843009)))):
  +v = Mask.octet(l, Bit.word(w))
  %hit : Mask.Marked(l, Bytes.find.mask(U32.xor(w, U32.mul(_, 16843009))))
  %Equal.sym(U32, Bytes.b8(U32.shrn(w, Mask.lane.shift(l))), Mask.byte.word(v), Mask.read.lane(l, w)) :
    Mask.Marked(l, Bytes.find.mask(U32.xor(w, U32.mul(_, 16843009))))
  Mask.marked(l, U32.xor(w, U32.mul(Mask.byte.word(v), 16843009)), Mask.equal.lane(l, v, w, {==}))

def merged(r: Array<U32> & U32) -> U32:
  (a, mask) = r
  mask

def find_probe(+l: Mask.Lane, +w: U32, +c: U32, +prior: U32, +later: U32, -a: Array<U32>,
    hit: {Bytes.b8(U32.shrn(w, Mask.lane.shift(l))) == c : U32}) ->
    {U32.is_ne(U32.or(merged(Bytes.find.merge((a, w), prior, U32.mul(c, 16843009))), later), 0) == True{} : Bool}:
  +mark = Bytes.find.mask(U32.xor(w, U32.mul(c, 16843009)))
  Mask.nonzero(l, U32.or(U32.or(prior, mark), later),
    Mask.or.left(l, U32.or(prior, mark), later, Mask.or.right(l, prior, mark, find_mark(l, w, c, hit))))

def Laws.string_roundtrip_reverse(len, buf, valid, limit, bound, fits):
  Reverse.reverse(len, buf, valid, limit, bound, fits)

def Laws.canonical_from_string(s, limit, bound, fits):
  Reverse.canonical_from_string(s, limit, bound, fits)

def Laws.canonical_set(len, buf, i, v, valid, limit, bound, fits):
  Ops.canonical_set(len, buf, i, v, valid, limit, bound, fits)

def Laws.canonical_put(len, buf, i, n, be, v, valid, limit, bound, fits):
  Put.canonical_put(len, buf, i, n, be, v, valid, limit, bound, fits)

def Laws.canonical_put64(len, buf, i, be, v, valid, limit, bound, fits):
  Put.canonical_put64(len, buf, i, be, v, valid, limit, bound, fits)

def Laws.canonical_u32_show(n):
  Put.canonical_u32_show(n)

def canon_or_none_dc(m: Maybe<&1, Bytes.Bytes>) -> {Laws.canon_or_none(m) == Hex.dc(m) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{b}:
      {==}

def Laws.canonical_from_hex(s, limit, bound, fits):
  Equal.trans(Bool, Laws.canon_or_none(Bytes.from_hex(s)), Hex.dc(Bytes.from_hex(s)), True{}, canon_or_none_dc(Bytes.from_hex(s)), Hex.canonical_from_hex(s, limit, bound, fits))

def Laws.hex_roundtrip(len, buf, valid, limit, bound, fits):
  Hex.hex_roundtrip(len, buf, valid, limit, bound, fits)

def Laws.canonical_from_base64(s, limit, bound, fits):
  Equal.trans(Bool, Laws.canon_or_none(Bytes.from_base64(s)), Hex.dc(Bytes.from_base64(s)), True{}, canon_or_none_dc(Bytes.from_base64(s)), B64.canonical_from_base64(s, limit, bound, fits))

def Laws.base64_roundtrip(len, buf, valid, limit, bound, fits):
  B64rt.base64_roundtrip(len, buf, valid, limit, bound, fits)

def Laws.slice_model(len, buf, start, n, valid, limit, bound, fits):
  Buffer.slice_model(len, buf, start, n, valid, limit, bound, fits)

def Laws.slice_canonical(len, buf, start, n, valid, limit, bound, fits):
  Buffer.slice_canonical(len, buf, start, n, valid, limit, bound, fits)

def Laws.append_model(la, ba, lb, bb, va, vb, limit, bound, fits):
  Buffer.append_model(la, ba, lb, bb, va, vb, limit, bound, fits)

def Laws.append_canonical(la, ba, lb, bb, va, vb, limit, bound, fits):
  Buffer.append_canonical(la, ba, lb, bb, va, vb, limit, bound, fits)

def Laws.concat_model(xs, valid, limit, bound, fits):
  Buffer.concat_model(xs, valid, limit, bound, fits)

def Laws.concat_canonical(xs, valid, limit, bound, fits):
  Buffer.concat_canonical(xs, valid, limit, bound, fits)

def Laws.clone_copies(len, buf):
  Ops.clone_copies(len, buf)

def Laws.canonical_new(n, fits):
  Canonical.canonical_new(n, fits)

def Laws.get_set_same(len, buf, i, v, inside):
  Access.get_set_same(len, buf, i, v, inside)

def Laws.get_set_other(len, buf, i, j, v, valid, limit, bound, fits, distinct):
  Access.get_set_other(len, buf, i, j, v, valid, limit, bound, fits, distinct)

def Laws.u32_roundtrip_all(n):
  Equal.cong(Maybe<&2, U32>, Maybe<&2, Nat>, m => Maybe.map(&2, U32, Nat, U32.to_nat, m),
    Bytes.u32.read(Bytes.u32.show(n)), Some{n}, DecimalProof.raw(n))

def octets_mask(+s: String, octets: Laws.Octets(s)) -> {AppendProof.mask(s) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +tail}:
      (head, rest) = octets
      Equal.trans(String, AppendProof.mask(s), SCon{Chr{c}, AppendProof.mask(tail)}, s,
        Equal.cong(U32, String, x => SCon{Chr{x}, AppendProof.mask(tail)}, Bytes.b8(c), c, WordProof.and255_small(c, head)),
        Equal.cong(String, String, x => SCon{Chr{c}, x}, AppendProof.mask(tail), tail, octets_mask(tail, rest)))

def Laws.string_roundtrip(s, octets, limit, bound, fits):
  Equal.trans(String, Bytes.to_string(Bytes.from_string(s)), AppendProof.mask(s), s,
    AppendProof.canonical_roundtrip(s, limit, bound, fits), octets_mask(s, octets))

def Laws.canonical_append(a, b, oa, ob, limit, hn, hu):
  Equal.trans(String, Bytes.to_string(Bytes.append(Bytes.from_string(a), Bytes.from_string(b))), AppendProof.mask(a) ++ AppendProof.mask(b), a ++ b,
    Buffer.canonical_append(a, b, limit, hn, hu),
    Equal.trans(String, AppendProof.mask(a) ++ AppendProof.mask(b), a ++ AppendProof.mask(b), a ++ b,
      Equal.cong(String, String, x => x ++ AppendProof.mask(b), AppendProof.mask(a), a, octets_mask(a, oa)),
      Equal.cong(String, String, x => a ++ x, AppendProof.mask(b), b, octets_mask(b, ob))))
