import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ./packed-input-proof.bend as Input
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as Search
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def found(+s: String) -> Maybe<&2, U32>:
  Hub.find_from_tree(Local.count(s, 0), Packed.from_string(s), Http.head.blank(), 0)

def pair(+s: String) -> {Bytes.find.from(Input.pack(s), Http.head.blank(), 0) == (Input.pack(s), found(s)) : Bytes.Bytes & Maybe<&2, U32>}:
  Hub.find_from_bridge(Local.count(s, 0), Packed.from_string(s), Http.head.blank(), 0)

def located(+s: String, +limit: Nat, +size: Input.TextBound(s, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(String.length(Http.head.blank()), limit)) ->
    {Search.position(found(s)) == Search.seek(Bytes.to_string(Input.pack(s)), Http.head.blank(), 0n) : Maybe<&2, Nat>}:
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  +needle = Http.head.blank()
  %pair(s) : {Search.result(_) == Search.seek(Bytes.to_string(Input.pack(s)), needle, 0n) : Maybe<&2, Nat>}
  Search.seek_linked_tree(n, t, needle, 0, Head.canonical_shape(n, t, Input.from_canonical(s, limit, size, fits)),
    limit, Input.from_bounded(s, limit, size, fits), fits, room)

def seek(+s: String, +limit: Nat, +size: Input.TextBound(s, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(String.length(Http.head.blank()), limit)) ->
    {Search.position(found(s)) == Search.seek(Packed.mask(s), Http.head.blank(), 0n) : Maybe<&2, Nat>}:
  %Equal.sym(String, Bytes.to_string(Input.pack(s)), Packed.mask(s), Input.from_octets(s, limit, size, fits)) :
    {Search.position(found(s)) == Search.seek(_, Http.head.blank(), 0n) : Maybe<&2, Nat>}
  located(s, limit, size, fits, room)
