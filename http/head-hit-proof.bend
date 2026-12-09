import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ./head-append-proof.bend as Append
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as Search
import ../bytes/search-hit-proof.bend as Hit
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def found(+n: U32, +t: Tree.Tree<U32>, +i: U32, +limit: Nat, canon: Head.Canon(n, t),
    size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(String.length(Http.head.blank()), limit),
    hit: {Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0) == (Head.Buf(n, t), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Search.seek(Bytes.to_string(Head.Buf(n, t)), Http.head.blank(), 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>}:
  +s = Bytes.to_string(Head.Buf(n, t))
  +needle = Http.head.blank()
  %Search.seek_linked_tree(n, t, needle, 0, Head.canonical_shape(n, t, canon), limit, size, fits, room) :
    {_ == Some{U32.to_nat(i)} : Maybe<&2, Nat>}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Head.Buf(n, t), needle, 0), (Head.Buf(n, t), Some{i}), hit) :
    {Search.result(_) == Some{U32.to_nat(i)} : Maybe<&2, Nat>}
  {==}

def model_hit(+n: U32, +t: Tree.Tree<U32>, +i: U32, +limit: Nat, canon: Head.Canon(n, t),
    size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(String.length(Http.head.blank()), limit),
    hit: {Search.seek(Bytes.to_string(Head.Buf(n, t)), Http.head.blank(), 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>}) ->
    {Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0) == (Head.Buf(n, t), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}:
  +needle = Http.head.blank()
  +s = Bytes.to_string(Head.Buf(n, t))
  +m = Hub.find_from_tree(n, t, needle, 0)
  +eq = Hub.find_from_bridge(n, t, needle, 0)
  +e : {Search.position(m) == Some{U32.to_nat(i)} : Maybe<&2, Nat>} = (
    %eq : {Search.result(_) == Some{U32.to_nat(i)} : Maybe<&2, Nat>}
    %Equal.sym(Maybe<&2, Nat>, Search.result(Bytes.find.from(Head.Buf(n, t), needle, 0)), Search.seek(s, needle, 0n),
        Search.seek_linked_tree(n, t, needle, 0, Head.canonical_shape(n, t, canon), limit, size, fits, room)) :
      {_ == Some{U32.to_nat(i)} : Maybe<&2, Nat>}
    hit)
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Head.Buf(n, t), needle, 0), (Head.Buf(n, t), m), eq) :
    {_ == (Head.Buf(n, t), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}
  Equal.cong(Maybe<&2, U32>, Bytes.Bytes & Maybe<&2, U32>, p => (Head.Buf(n, t), p), m, Some{i}, Head.position_inj(m, Some{i}, e))

def after_append_of(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +i: U32, +limit: Nat,
    size: Head.Bounded(U32.add(a, b), limit), fits: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(String.length(Http.head.blank()), limit),
    +hit: {Search.seek(Bytes.to_string(Head.Buf(a, t)), Http.head.blank(), 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>}, fs: Append.ResumeFacts(a, t, b, u)) ->
    {Bytes.find.from(Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), Http.head.blank(), 0) ==
      (Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}:
  (canon, text) = fs
  +n = U32.add(a, b)
  +out = Packed.append(a, t, b, u)
  +needle = Http.head.blank()
  +prefix = Bytes.to_string(Head.Buf(a, t))
  +tail = Bytes.to_string(Head.Buf(b, u))
  +s = Bytes.to_string(Head.Buf(n, out))
  +same : {Search.seek(s, needle, 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>} = (
    %Equal.sym(String, s, prefix ++ tail, text) : {Search.seek(_, needle, 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>}
    Hit.seek_hit(needle, prefix, tail, U32.to_nat(i), Hit.hit_fits(needle, prefix, U32.to_nat(i), hit), hit))
  %Equal.sym(Bytes.Bytes, Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), Head.Buf(n, out), Hub.append_bridge(a, t, b, u)) :
    {Bytes.find.from(_, needle, 0) == (_, Some{i}) : Bytes.Bytes & Maybe<&2, U32>}
  model_hit(n, out, i, limit, canon, size, fits, room, same)

def after_append(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +i: U32, +limit: Nat,
    +ca: Head.Canon(a, t), cb: Head.Canon(b, u), +size: Append.SumBound(a, b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit),
    hit: {Bytes.find.from(Head.Buf(a, t), Http.head.blank(), 0) == (Head.Buf(a, t), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Bytes.find.from(Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), Http.head.blank(), 0) ==
      (Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}:
  after_append_of(a, t, b, u, i, limit, Append.sum_bound(a, b, limit, size, fits), fits, room,
    found(a, t, i, limit, ca, Append.left_bound(a, b, limit, size), fits, room, hit), Append.facts(a, t, b, u, limit, ca, cb, size, fits))
