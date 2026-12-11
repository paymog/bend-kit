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
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/decimal-proof.bend as Decimal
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

def drop(v: Bytes.View, +start: U32) -> Bytes.View:
  slice(v, start, 4294967295)

def take_dropped(v: Bytes.View, +start: U32, +width: U32, len: {String.length(Bytes.observe(v)) == Bytes.count(v) : Nat},
    fits: N.le(Bytes.count(v), U32.to_nat(width))) ->
    {String.take(String.drop(Bytes.observe(v), U32.to_nat(start)), U32.to_nat(width)) == String.drop(Bytes.observe(v), U32.to_nat(start)) : String}:
  Bytes.View{+n, +t} = v
  +s = Bytes.observe(Bytes.View{n, t})
  +j = U32.to_nat(start)
  +m = U32.to_nat(width)
  +r = String.drop(s, j)
  +fit : N.le(String.length(r), m) = (
    %Equal.sym(String, r, Lane.drop_s(j, s), Slice.drop_bridge(s, j)) : N.le(String.length(_), m)
    %Equal.sym(Nat, String.length(Lane.drop_s(j, s)), Nat.sub(String.length(s), j), Model.length_drop(j, s)) : N.le(_, m)
    %Equal.sym(Nat, String.length(s), U32.to_nat(n), len) : N.le(Nat.sub(_, j), m)
    N.le_trans(Nat.sub(U32.to_nat(n), j), U32.to_nat(n), m, N.sub_le(U32.to_nat(n), j), fits))
  %Equal.sym(String, String.take(r, m), Model.take_s(m, r), Slice.take_bridge(r, m)) : {_ == r : String}
  Model.take_past(m, r, fit)

def DropFacts(+v: Bytes.View, +start: U32) -> Type:
  {Bytes.observe(drop(v, start)) == String.drop(Bytes.observe(v), U32.to_nat(start)) : String} & Bytes.Canonical(drop(v, start))

def fit_width(+n: U32, +width: U32, e: {U32.is_le(n, width) == True{} : Bool}) ->
    N.le(U32.to_nat(n), U32.to_nat(width)):
  %L.u32_is_le_nat(n, width) : {_ == True{} : Bool}
  e

def min_right(+a: U32, +b: U32, fit: {U32.is_le(b, a) == True{} : Bool}) -> {U32.min(a, b) == b : U32}:
  U32{+x} = a
  U32{+y} = b
  ge : {U32.is_lt(U32{x}, U32{y}) == False{} : Bool} =
    (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), L.u32_is_lt_nat(U32{x}, U32{y})) : {_ == False{} : Bool};
      N.not_lt_of_le(U32.to_nat(U32{y}), U32.to_nat(U32{x}), fit_width(U32{y}, U32{x}, fit)))
  %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, ge) : {Bool.pick(U32, _, U32{x}, U32{y}) == U32{y} : U32}
  {==}

def drop_count(+n: U32, +start: U32) -> {Slice.slice_count(start, 4294967295, n) == Slice.slice_count(start, n, n) : U32}:
  +at = Slice.slice_start(start, n)
  +m = U32.sub(n, at)
  le : {U32.is_le(m, n) == True{} : Bool} = (
    %Equal.sym(Bool, U32.is_le(m, n), Nat.is_le(U32.to_nat(m), U32.to_nat(n)), L.u32_is_le_nat(m, n)) : {_ == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(m), Nat.sub(U32.to_nat(n), U32.to_nat(at)), L.u32_sub_nat(n, at, Slice.min_le(start, n))) : N.le(_, U32.to_nat(n))
    N.sub_le(U32.to_nat(n), U32.to_nat(at)))
  Equal.trans(U32, U32.min(4294967295, m), m, U32.min(n, m), min_right(4294967295, m, Decimal.u32_le_max(m)),
    Equal.sym(U32, U32.min(n, m), m, min_right(n, m, le)))

def width_of(v: Bytes.View) -> U32:
  Bytes.View{n, t} = v
  n

def drop_clamp(v: Bytes.View, +start: U32) -> {drop(v, start) == slice(v, start, width_of(v)) : Bytes.View}:
  Bytes.View{+n, +t} = v
  +at = Slice.slice_start(start, n)
  +a = Slice.slice_count(start, 4294967295, n)
  +b = Slice.slice_count(start, n, n)
  %drop_count(n, start) :
    {Bytes.View{a, Packed.copy(a, t, Packed.fresh(Local.depth(Local.words(a))), at, 0)} ==
      Bytes.View{_, Packed.copy(_, t, Packed.fresh(Local.depth(Local.words(_))), at, 0)} : Bytes.View}
  {==}

def drop_observed(+v: Bytes.View, +start: U32, +width: U32,
    len: {String.length(Bytes.observe(v)) == Bytes.count(v) : Nat}, fits: N.le(Bytes.count(v), U32.to_nat(width)),
    window: {Bytes.observe(slice(v, start, width)) == String.take(String.drop(Bytes.observe(v), U32.to_nat(start)), U32.to_nat(width)) : String} & Bytes.Canonical(slice(v, start, width))) ->
    {Bytes.observe(slice(v, start, width)) == String.drop(Bytes.observe(v), U32.to_nat(start)) : String} & Bytes.Canonical(slice(v, start, width)):
  (text, canonical) = window
  (Equal.trans(String, Bytes.observe(slice(v, start, width)), String.take(String.drop(Bytes.observe(v), U32.to_nat(start)), U32.to_nat(width)),
    String.drop(Bytes.observe(v), U32.to_nat(start)), text, take_dropped(v, start, width, len, fits)), canonical)

def drop_facts(+v: Bytes.View, +start: U32, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n))) -> DropFacts(v, start):
  Bytes.View{+n, +t} = v
  +p : Bytes.View = Bytes.View{n, t}
  %Equal.sym(Bytes.View, drop(p, start), slice(p, start, n), drop_clamp(p, start)) :
    {Bytes.observe(_) == String.drop(Bytes.observe(p), U32.to_nat(start)) : String} & Bytes.Canonical(_)
  drop_observed(p, start, n, Bytes.visible_length(p, bound, valid, room, wide), N.le_refl(U32.to_nat(n)),
    window(p, start, n, bound, valid, room, wide))

def same_view(+v: Bytes.View, +bound: Nat, valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    wide: N.le(bound, L.pow2(32n)), sliced: DropFacts(v, 0)) ->
    {Bytes.wire(drop(v, 0)) == Bytes.wire(v) : B.Bytes}:
  (text, clean) = sliced
  +dr = drop(v, 0)
  Bytes.ext(dr, v, clean, valid, bound, Bytes.room_le(Bytes.count(dr), Bytes.count(v), bound, size_le(v, 0, 4294967295), room),
    room, wide, Equal.trans(String, Bytes.observe(dr), String.drop(Bytes.observe(v), 0n), Bytes.observe(v), text, Slice.drop_bridge(Bytes.observe(v), 0n)))

def drop_zero(+v: Bytes.View, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n))) -> {Bytes.wire(drop(v, 0)) == Bytes.wire(v) : B.Bytes}:
  same_view(v, bound, valid, room, wide, drop_facts(v, 0, bound, valid, room, wide))
