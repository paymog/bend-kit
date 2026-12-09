import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ./head-append-proof.bend as Append
import ./head-hit-proof.bend as HitHead
import ./packed-chunk-proof.bend as Bulk
import ./chunk-view-proof.bend as View
import ./chunk-proof.bend as Chunk
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/search-proof.bend as Search
import ../bytes/search-hit-proof.bend as Hit
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def take_prefix(+prefix: String, +tail: String, +n: Nat, fit: MNat.le(n, String.length(prefix))) ->
    {Model.take_s(n, prefix ++ tail) == Model.take_s(n, prefix) : String}:
  %Equal.sym(String, Model.take_s(n, prefix ++ tail), Model.take_s(n, prefix) ++ Model.take_s(Nat.sub(n, String.length(prefix)), tail), Model.take_append(n, prefix, tail)) :
    {_ == Model.take_s(n, prefix) : String}
  %Equal.sym(Nat, Nat.sub(n, String.length(prefix)), 0n, MNat.sub_eq_zero_of_le(n, String.length(prefix), fit)) :
    {Model.take_s(n, prefix) ++ Model.take_s(_, tail) == Model.take_s(n, prefix) : String}
  Chunk.append_nil(Model.take_s(n, prefix))

def drop_prefix(+prefix: String, +tail: String, +n: Nat, fit: MNat.le(n, String.length(prefix))) ->
    {Lane.drop_s(n, prefix ++ tail) == Lane.drop_s(n, prefix) ++ tail : String}:
  %Equal.sym(String, Lane.drop_s(n, prefix ++ tail), Lane.drop_s(n, prefix) ++ Lane.drop_s(Nat.sub(n, String.length(prefix)), tail), Model.drop_append(n, prefix, tail)) :
    {_ == Lane.drop_s(n, prefix) ++ tail : String}
  %Equal.sym(Nat, Nat.sub(n, String.length(prefix)), 0n, MNat.sub_eq_zero_of_le(n, String.length(prefix), fit)) :
    {Lane.drop_s(n, prefix) ++ Lane.drop_s(_, tail) == Lane.drop_s(n, prefix) ++ tail : String}
  {==}

def take_text(+n: U32, +t: Tree.Tree<U32>, +w: U32, +limit: Nat,
    +canon: Head.Canon(n, t), +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Bulk.slice(n, t, 0, w)) == Model.take_s(U32.to_nat(w), Bytes.to_string(Head.Buf(n, t))) : String}:
  %Equal.sym(String, Bytes.to_string(Head.Buf(n, t)), Search.visible(n, t), View.visible_eq(n, t, canon, limit, size, fits)) :
    {Bytes.to_string(Bulk.slice(n, t, 0, w)) == Model.take_s(U32.to_nat(w), _) : String}
  View.window(n, t, 0, w, canon, limit, size, fits)

def drop_text(+n: U32, +t: Tree.Tree<U32>, +w: U32, +limit: Nat,
    +canon: Head.Canon(n, t), +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), in_bounds: MNat.le(U32.to_nat(w), U32.to_nat(n))) ->
    {Bytes.to_string(Bulk.slice(n, t, w, U32.sub(n, w))) == Lane.drop_s(U32.to_nat(w), Bytes.to_string(Head.Buf(n, t))) : String}:
  %Equal.sym(String, Bytes.to_string(Head.Buf(n, t)), Search.visible(n, t), View.visible_eq(n, t, canon, limit, size, fits)) :
    {Bytes.to_string(Bulk.slice(n, t, w, U32.sub(n, w))) == Lane.drop_s(U32.to_nat(w), _) : String}
  View.tail_slice(n, t, w, canon, limit, size, fits, in_bounds)

def add_bound(+i: U32, +w: U32, +n: U32, +within: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), U32.to_nat(n))) ->
    MNat.le(U32.to_nat(U32.add(i, w)), U32.to_nat(n)):
  +k = Nat.add(U32.to_nat(i), U32.to_nat(w))
  +small : MNat.lt(k, Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(k, U32.to_nat(n), Lemmas.pow2(32n), within, Lemmas.u32_to_nat_lt(n))
  %Equal.sym(Nat, U32.to_nat(U32.add(i, w)), k, Lemmas.u32_add_nat(i, w, small)) : MNat.le(_, U32.to_nat(n))
  within

def cut_width(+a: U32, +t: Tree.Tree<U32>, +i: U32, +limit: Nat, +ca: Head.Canon(a, t), +size: Head.Bounded(a, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(String.length(Http.head.blank()), limit),
    hit: {Bytes.find.from(Head.Buf(a, t), Http.head.blank(), 0) == (Head.Buf(a, t), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    MNat.le(U32.to_nat(U32.add(i, 4)), U32.to_nat(a)):
  +prefix = Bytes.to_string(Head.Buf(a, t))
  +needle = Http.head.blank()
  +k = Nat.add(U32.to_nat(i), 4n)
  +within : MNat.le(k, U32.to_nat(a)) = (
    %Append.linked_length(a, t, ca, limit, size, fits) : MNat.le(k, _)
    Hit.seek_bound(needle, prefix, U32.to_nat(i), HitHead.found(a, t, i, limit, ca, size, fits, room, hit)))
  add_bound(i, 4, a, within)

def head_same(+a: U32, +t: Tree.Tree<U32>, +n: U32, +v: Tree.Tree<U32>, +tail: String, +w: U32, +limit: Nat,
    +ca: Head.Canon(a, t), +cn: Head.Canon(n, v), +s1: Head.Bounded(a, limit), +s2: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    in_bounds: MNat.le(U32.to_nat(w), U32.to_nat(a)),
    text: {Bytes.to_string(Head.Buf(n, v)) == Bytes.to_string(Head.Buf(a, t)) ++ tail : String}) ->
    {Bytes.to_string(Bulk.slice(n, v, 0, w)) == Bytes.to_string(Bulk.slice(a, t, 0, w)) : String}:
  +prefix = Bytes.to_string(Head.Buf(a, t))
  +s = Bytes.to_string(Head.Buf(n, v))
  +wn = U32.to_nat(w)
  +fit : MNat.le(wn, String.length(prefix)) = (%Equal.sym(Nat, String.length(prefix), U32.to_nat(a), Append.linked_length(a, t, ca, limit, s1, fits)) : MNat.le(wn, _); in_bounds)
  %Equal.sym(String, Bytes.to_string(Bulk.slice(n, v, 0, w)), Model.take_s(wn, s), take_text(n, v, w, limit, cn, s2, fits)) :
    {_ == Bytes.to_string(Bulk.slice(a, t, 0, w)) : String}
  %Equal.sym(String, Bytes.to_string(Bulk.slice(a, t, 0, w)), Model.take_s(wn, prefix), take_text(a, t, w, limit, ca, s1, fits)) :
    {Model.take_s(wn, s) == _ : String}
  %Equal.sym(String, s, prefix ++ tail, text) : {Model.take_s(wn, _) == Model.take_s(wn, prefix) : String}
  take_prefix(prefix, tail, wn, fit)

def rest_append(+a: U32, +t: Tree.Tree<U32>, +n: U32, +v: Tree.Tree<U32>, +tail: String, +w: U32, +limit: Nat,
    +ca: Head.Canon(a, t), +cn: Head.Canon(n, v), +s1: Head.Bounded(a, limit), +s2: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +in_bounds: MNat.le(U32.to_nat(w), U32.to_nat(a)), in_new: MNat.le(U32.to_nat(w), U32.to_nat(n)),
    text: {Bytes.to_string(Head.Buf(n, v)) == Bytes.to_string(Head.Buf(a, t)) ++ tail : String}) ->
    {Bytes.to_string(Bulk.slice(n, v, w, U32.sub(n, w))) == Bytes.to_string(Bulk.slice(a, t, w, U32.sub(a, w))) ++ tail : String}:
  +prefix = Bytes.to_string(Head.Buf(a, t))
  +s = Bytes.to_string(Head.Buf(n, v))
  +wn = U32.to_nat(w)
  +fit : MNat.le(wn, String.length(prefix)) = (%Equal.sym(Nat, String.length(prefix), U32.to_nat(a), Append.linked_length(a, t, ca, limit, s1, fits)) : MNat.le(wn, _); in_bounds)
  %Equal.sym(String, Bytes.to_string(Bulk.slice(n, v, w, U32.sub(n, w))), Lane.drop_s(wn, s), drop_text(n, v, w, limit, cn, s2, fits, in_new)) :
    {_ == Bytes.to_string(Bulk.slice(a, t, w, U32.sub(a, w))) ++ tail : String}
  %Equal.sym(String, Bytes.to_string(Bulk.slice(a, t, w, U32.sub(a, w))), Lane.drop_s(wn, prefix), drop_text(a, t, w, limit, ca, s1, fits, in_bounds)) :
    {Lane.drop_s(wn, s) == _ ++ tail : String}
  %Equal.sym(String, s, prefix ++ tail, text) : {Lane.drop_s(wn, _) == Lane.drop_s(wn, prefix) ++ tail : String}
  drop_prefix(prefix, tail, wn, fit)
