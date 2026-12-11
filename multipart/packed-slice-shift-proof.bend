import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/slice-proof.bend as Text
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./drop-size-proof.bend as Size
import ./delimiter-rank-proof.bend as Cut
import ./packed-split-proof.bend as Split
import ./slice-shift-proof.bend as Shift

def drop_from(+v: Bytes.View, +p: U32, +k: U32, +j: U32, +bound: Nat, +room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    pos: {U32.to_nat(j) == Nat.add(U32.to_nat(p), U32.to_nat(k)) : Nat}, root: Slice.DropFacts(v, p), large: Slice.DropFacts(v, j),
    small: Slice.DropFacts(Slice.drop(v, p), k)) ->
    {Bytes.wire(Slice.drop(v, j)) == Bytes.wire(Slice.drop(Slice.drop(v, p), k)) : B.Bytes}:
  (seen, cr) = root
  (l, lc) = large
  (r, rc) = small
  +s = Bytes.observe(v)
  +t = Slice.drop(v, p)
  +a = Slice.drop(v, j)
  +b = Slice.drop(t, k)
  same : {Bytes.observe(a) == Bytes.observe(b) : String} = (
    %Equal.sym(String, Bytes.observe(a), String.drop(s, U32.to_nat(j)), l) : {_ == Bytes.observe(b) : String}
    %Equal.sym(String, Bytes.observe(b), String.drop(Bytes.observe(t), U32.to_nat(k)), r) : {String.drop(s, U32.to_nat(j)) == _ : String}
    %Equal.sym(String, Bytes.observe(t), String.drop(s, U32.to_nat(p)), seen) : {String.drop(s, U32.to_nat(j)) == String.drop(_, U32.to_nat(k)) : String}
    %Equal.sym(Nat, U32.to_nat(j), Nat.add(U32.to_nat(p), U32.to_nat(k)), pos) : {String.drop(s, _) == String.drop(String.drop(s, U32.to_nat(p)), U32.to_nat(k)) : String}
    Shift.tail(U32.to_nat(p), U32.to_nat(k), s))
  Bytes.ext(a, b, lc, rc, bound, Size.room(v, j, bound, room), Size.room(t, k, bound, Size.room(v, p, bound, room)), wide, same)

def tail(+v: Bytes.View, +p: U32, +k: U32, +j: U32, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), pos: {U32.to_nat(j) == Nat.add(U32.to_nat(p), U32.to_nat(k)) : Nat}) ->
    {Bytes.wire(Slice.drop(v, j)) == Bytes.wire(Slice.drop(Slice.drop(v, p), k)) : B.Bytes}:
  +t = Slice.drop(v, p)
  drop_from(v, p, k, j, bound, room, wide, pos, Slice.drop_facts(v, p, bound, valid, room, wide), Slice.drop_facts(v, j, bound, valid, room, wide),
    Slice.drop_facts(t, k, bound, Cut.canonical(v, p, Slice.drop_facts(v, p, bound, valid, room, wide)), Size.room(v, p, bound, room), wide))

def PrefixFacts(+v: Bytes.View, +n: U32) -> Type:
  {Bytes.observe(Slice.slice(v, 0, n)) == String.take(Bytes.observe(v), U32.to_nat(n)) : String} & Bytes.Canonical(Slice.slice(v, 0, n))

def front(+v: Bytes.View, +n: U32, +bound: Nat, valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n))) -> PrefixFacts(v, n):
  +s = Bytes.observe(v)
  %Text.drop_bridge(s, 0n) :
    {Bytes.observe(Slice.slice(v, 0, n)) == String.take(_, U32.to_nat(n)) : String} & Bytes.Canonical(Slice.slice(v, 0, n))
  Slice.window(v, 0, n, bound, valid, room, wide)

def prefix_from(+v: Bytes.View, +p: U32, +k: U32, +j: U32, +bound: Nat, +room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    pos: {U32.to_nat(j) == Nat.add(U32.to_nat(p), U32.to_nat(k)) : Nat}, source: Slice.DropFacts(v, p),
    whole: PrefixFacts(v, j), left: PrefixFacts(v, p), right: PrefixFacts(Slice.drop(v, p), k)) ->
    {B.append(Bytes.wire(Slice.slice(v, 0, p)), Bytes.wire(Slice.slice(Slice.drop(v, p), 0, k))) == Bytes.wire(Slice.slice(v, 0, j)) : B.Bytes}:
  (seen, ct) = source
  (w, cw) = whole
  (l, cl) = left
  (r, cr) = right
  +s = Bytes.observe(v)
  +t = Slice.drop(v, p)
  +a = Slice.slice(v, 0, p)
  +b = Slice.slice(t, 0, k)
  +both = Slice.slice(v, 0, j)
  text : {Bytes.observe(a) ++ Bytes.observe(b) == Bytes.observe(both) : String} = (
    %Equal.sym(String, Bytes.observe(a), String.take(s, U32.to_nat(p)), l) : {_ ++ Bytes.observe(b) == Bytes.observe(both) : String}
    %Equal.sym(String, Bytes.observe(b), String.take(Bytes.observe(t), U32.to_nat(k)), r) : {String.take(s, U32.to_nat(p)) ++ _ == Bytes.observe(both) : String}
    %Equal.sym(String, Bytes.observe(t), String.drop(s, U32.to_nat(p)), seen) :
      {String.take(s, U32.to_nat(p)) ++ String.take(_, U32.to_nat(k)) == Bytes.observe(both) : String}
    %Equal.sym(String, Bytes.observe(both), String.take(s, U32.to_nat(j)), w) :
      {String.take(s, U32.to_nat(p)) ++ String.take(String.drop(s, U32.to_nat(p)), U32.to_nat(k)) == _ : String}
    %Equal.sym(Nat, U32.to_nat(j), Nat.add(U32.to_nat(p), U32.to_nat(k)), pos) :
      {String.take(s, U32.to_nat(p)) ++ String.take(String.drop(s, U32.to_nat(p)), U32.to_nat(k)) == String.take(s, _) : String}
    Equal.sym(String, String.take(s, Nat.add(U32.to_nat(p), U32.to_nat(k))), String.take(s, U32.to_nat(p)) ++ String.take(String.drop(s, U32.to_nat(p)), U32.to_nat(k)),
      Shift.prefix(U32.to_nat(p), U32.to_nat(k), s)))
  Split.close(both, a, b, bound, cw, Bytes.room_le(Bytes.count(both), Bytes.count(v), bound, Slice.size_le(v, 0, j), room), wide,
    cl, cr, Bytes.room_le(Bytes.count(a), Bytes.count(v), bound, Slice.size_le(v, 0, p), room),
    Bytes.room_le(Bytes.count(b), Bytes.count(t), bound, Slice.size_le(t, 0, k), Size.room(v, p, bound, room)), text)

def prefix(+v: Bytes.View, +p: U32, +k: U32, +j: U32, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), pos: {U32.to_nat(j) == Nat.add(U32.to_nat(p), U32.to_nat(k)) : Nat}) ->
    {B.append(Bytes.wire(Slice.slice(v, 0, p)), Bytes.wire(Slice.slice(Slice.drop(v, p), 0, k))) == Bytes.wire(Slice.slice(v, 0, j)) : B.Bytes}:
  +t = Slice.drop(v, p)
  prefix_from(v, p, k, j, bound, room, wide, pos, Slice.drop_facts(v, p, bound, valid, room, wide),
    front(v, j, bound, valid, room, wide), front(v, p, bound, valid, room, wide),
    front(t, k, bound, Cut.canonical(v, p, Slice.drop_facts(v, p, bound, valid, room, wide)), Size.room(v, p, bound, room), wide))
