import Base
import ./hpack.bend as Hp
import ./huffman.bend as Huff
import ./huffman-stream-proof.bend as Stream
import ./huffman-size-proof.bend as Size
import ./huffman-round-proof.bend as HuffRound
import ../bytes/append-proof.bend as Packed
import ../bytes/word-proof.bend as WordProof
import ../bytes/hub-proof.bend as Hub
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def octet.ok(+w: U32, h: MNat.lt(U32.to_nat(w), 256n)) -> {U32.is_le(w, 255) == True{} : Bool}:
  %Lemmas.u32_cmp_nat_sym(w, 255) : {Cmp.is_le(_) == True{} : Bool}
  MNat.le_of_lt_succ(U32.to_nat(w), 255n, h)

def raw.ok(+s: String, proof: Stream.Octets(s)) -> {Hp.octets.valid(s) == True{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+w}, +t}:
      (head, tail) = proof
      %Equal.sym(Bool, Hp.octets.valid(t), True{}, raw.ok(t, tail)) : {Bool.and(U32.is_le(w, 255), _) == True{} : Bool}
      %Equal.sym(Bool, U32.is_le(w, 255), True{}, octet.ok(w, head)) : {Bool.and(_, True{}) == True{} : Bool}
      {==}

def raw.encoded(+s: String, valid: {Hp.octets.valid(s) == True{} : Bool}) ->
    {Hp.literal.raw(s) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  %Equal.sym(Bool, Hp.octets.valid(s), True{}, valid) :
    {Maybe.bind(&1, Unit, Bytes.Bytes, Hp.within(_), u => Some{Bytes.from_string(s)}) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  {==}

def octet.lt(+w: U32, h: MNat.lt(U32.to_nat(w), 256n)) -> {U32.is_lt(w, 256) == True{} : Bool}:
  %Lemmas.u32_cmp_nat_sym(w, 256) : {Cmp.is_lt(_) == True{} : Bool}
  h

def raw.mask(+s: String, proof: Stream.Octets(s)) -> {Packed.mask(s) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+w}, +t}:
      (head, tail) = proof
      %WordProof.and255_small(w, octet.lt(w, head)) : {SCon{Chr{Bytes.b8(w)}, Packed.mask(t)} == SCon{Chr{_}, t} : String}
      %raw.mask(t, tail) : {SCon{Chr{Bytes.b8(w)}, Packed.mask(t)} == SCon{Chr{Bytes.b8(w)}, _} : String}
      {==}

def after(huff: Bool, m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, String>:
  match m:
    case None{}: None{}
    case Some{b}: Hp.literal.decoded(huff, b)

def raw.with_text(+s: String, checked: {Hp.octets.valid(s) == True{} : Bool},
    text: {Bytes.to_string(Bytes.from_string(s)) == s : String}) ->
    {after(False{}, Hp.literal.raw(s)) == Some{s} : Maybe<&2, String>}:
  %Equal.sym(Bool, Hp.octets.valid(s), True{}, checked) :
    {after(False{}, Maybe.bind(&1, Unit, Bytes.Bytes, Hp.within(_), u => Some{Bytes.from_string(s)})) == Some{s} : Maybe<&2, String>}
  Equal.cong(String, Maybe<&2, String>, x => Some{x}, Bytes.to_string(Bytes.from_string(s)), s, text)

def raw.with_octets(+s: String, both: Stream.Octets(s) & Stream.Octets(s),
    masked: {Bytes.to_string(Bytes.from_string(s)) == Packed.mask(s) : String}) ->
    {after(False{}, Hp.literal.raw(s)) == Some{s} : Maybe<&2, String>}:
  (checked, octets) = both
  raw.with_text(s, raw.ok(s, checked),
    Equal.trans(String, Bytes.to_string(Bytes.from_string(s)), Packed.mask(s), s, masked, raw.mask(s, octets)))

def raw.bridge(+s: String, +n: U32, +t: Tree.Tree<U32>,
    built: {Bytes.from_string(s) == Bytes.Bytes{n, Tree.reify(U32, t)} : Bytes.Bytes},
    local: {Local.from_string(s) == Local.Bytes{n, Tree.reify(U32, t)} : Local.Bytes}) ->
    {Bytes.to_string(Bytes.from_string(s)) == Local.to_string(Local.from_string(s)) : String}:
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{n, Tree.reify(U32, t)}, built) :
    {Bytes.to_string(_) == Local.to_string(Local.from_string(s)) : String}
  %Equal.sym(Local.Bytes, Local.from_string(s), Local.Bytes{n, Tree.reify(U32, t)}, local) :
    {Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}) == Local.to_string(_) : String}
  Hub.to_string.same(n, t)

def raw.packed(+s: String) -> {Bytes.to_string(Bytes.from_string(s)) == Local.to_string(Local.from_string(s)) : String}:
  raw.bridge(s, Local.count(s, 0), Packed.from_string(s), Hub.from_string.tree(s), Packed.from_bridge(s))

def raw.masked(+s: String, bridge: {Bytes.to_string(Bytes.from_string(s)) == Local.to_string(Local.from_string(s)) : String},
    packed: {Local.to_string(Local.from_string(s)) == Packed.mask(s) : String}) ->
    {Bytes.to_string(Bytes.from_string(s)) == Packed.mask(s) : String}:
  Equal.trans(String, Bytes.to_string(Bytes.from_string(s)), Local.to_string(Local.from_string(s)), Packed.mask(s), bridge, packed)

def raw(+s: String, +limit: Nat, proof: Stream.Octets(s), bound: MNat.lt(Nat.add(String.length(s), 3n), limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {after(False{}, Hp.literal.raw(s)) == Some{s} : Maybe<&2, String>}:
  raw.with_octets(s, HuffRound.clone(s, proof), raw.masked(s, raw.packed(s), Packed.canonical_roundtrip(s, limit, bound, fits)))

def huffman.after(m: Maybe<&1, Bytes.Bytes>) -> {after(True{}, m) == HuffRound.after(m) : Maybe<&2, String>}:
  match m:
    case None{}: {==}
    case Some{b}: {==}

def huffman.finish(+s: String, encoded: Maybe<&1, Bytes.Bytes>,
    decoded: {HuffRound.after(encoded) == Some{s} : Maybe<&2, String>}) ->
    {after(True{}, encoded) == Some{s} : Maybe<&2, String>}:
  %Equal.sym(Maybe<&2, String>, after(True{}, encoded), HuffRound.after(encoded), huffman.after(encoded)) :
    {_ == Some{s} : Maybe<&2, String>}
  decoded

def huffman(+s: String, +max: U32, octets: Stream.Octets(s), bound: Size.Bound(U32.to_nat(max), s, 0), eq: {max == 4294967295 : U32}) ->
    {after(True{}, Huff.encode(s)) == Some{s} : Maybe<&2, String>}:
  huffman.finish(s, Huff.encode(s), HuffRound.round(s, max, octets, bound, eq))
