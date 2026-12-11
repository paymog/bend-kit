import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as Slice
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/reverse-proof.bend as Reverse
import ./packed-append-proof.bend as Bytes

def slice(v: Bytes.View, +start: U32, +width: U32) -> Bytes.View:
  Bytes.View{+n, t} = v
  Bytes.View{Slice.slice_count(start, width, n), Slice.slice_tree(start, width, n, t)}

def bridge(v: Bytes.View, +start: U32, +width: U32) ->
    {B.slice(Bytes.wire(v), start, width) == (Bytes.wire(v), Bytes.wire(slice(v, start, width))) : B.Bytes & B.Bytes}:
  Bytes.View{n, t} = v
  Hub.slice_bridge(n, t, start, width)

def window(v: Bytes.View, +start: U32, +width: U32, +bound: Nat,
    +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n))) ->
    {Bytes.observe(slice(v, start, width)) == String.take(String.drop(Bytes.observe(v), U32.to_nat(start)), U32.to_nat(width)) : String} &
    Bytes.Canonical(slice(v, start, width)):
  Bytes.View{+n, +t} = v
  (Slice.slice_str.tree(n, t, start, width, valid, bound, room, wide), Slice.slice_canonical.tree(n, t, start, width, valid, bound, room, wide))

def packed(+s: String) -> Bytes.View:
  Bytes.View{Local.count(s, 0), Packed.from_string(s)}

def from_string(+s: String) -> {B.from_string(s) == Bytes.wire(packed(s)) : B.Bytes}:
  Hub.from_string.tree(s)

def observe(+s: String, +bound: Nat, +room: Bytes.room(String.length(s), bound), +wide: N.le(bound, L.pow2(32n))) ->
    {Bytes.count(packed(s)) == String.length(s) : Nat} & {Bytes.observe(packed(s)) == Packed.mask(s) : String} & Bytes.Canonical(packed(s)):
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  -buf : Local.Bytes = Local.Bytes{n, Tree.reify(U32, t)}
  +e = Packed.from_bridge(s)
  +text : {Local.to_string(buf) == Packed.mask(s) : String} =
    (%e : {Local.to_string(_) == Packed.mask(s) : String}; Packed.canonical_roundtrip(s, bound, room, wide))
  +canonical : {Local.canonical(buf) == True{} : Bool} =
    (%e : {Local.canonical(_) == True{} : Bool}; Reverse.canonical_from_string(s, bound, room, wide))
  (Packed.canonical_length(s, bound, room, wide), (text, canonical))

def size_le(v: Bytes.View, +start: U32, +width: U32) ->
    N.le(Bytes.count(slice(v, start, width)), Bytes.count(v)):
  Bytes.View{+n, t} = v
  +clamp = U32.min(start, n)
  +j = U32.to_nat(clamp)
  +m = U32.to_nat(n)
  +k = Bytes.count(slice(Bytes.View{n, t}, start, width))
  +hj = Slice.min_le(start, n)
  +cut : N.le(k, Nat.sub(m, j)) = (%L.u32_sub_nat(n, clamp, hj) : N.le(k, _); Slice.min_le(width, U32.sub(n, clamp)))
  +used : N.le(Nat.add(j, k), m) =
    (%N.add_sub_of_le(j, m, hj) : N.le(Nat.add(j, k), _); N.add_le_add_left(k, Nat.sub(m, j), j, cut))
  N.le_trans(k, Nat.add(j, k), m, N.le_add_left(k, j), used)
