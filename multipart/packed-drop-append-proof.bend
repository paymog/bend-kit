import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./suffix-proof.bend as Text

def joined(+a: Bytes.View, +b: Bytes.View, +j: U32, +bound: Nat, wide: N.le(bound, L.pow2(32n)),
    +left_fit: Bytes.room(Bytes.count(Bytes.append(a, b)), bound),
    right_fit: Bytes.room(Nat.add(Bytes.count(Slice.drop(a, j)), Bytes.count(b)), bound),
    inside: N.le(U32.to_nat(j), String.length(Bytes.observe(a))),
    both: {Bytes.observe(Bytes.append(a, b)) == Bytes.observe(a) ++ Bytes.observe(b) : String},
    old: {Bytes.observe(Slice.drop(a, j)) == String.drop(Bytes.observe(a), U32.to_nat(j)) : String},
    left: Slice.DropFacts(Bytes.append(a, b), j), right: Bytes.Facts(Slice.drop(a, j), b)) ->
    {Bytes.wire(Slice.drop(Bytes.append(a, b), j)) == Bytes.wire(Bytes.append(Slice.drop(a, j), b)) : B.Bytes}:
  (left_text, left_valid) = left
  (right_size, (right_text, right_valid)) = right
  +whole = Bytes.append(a, b)
  +lh = Slice.drop(whole, j)
  +rh = Bytes.append(Slice.drop(a, j), b)
  +s = Bytes.observe(a)
  +t = Bytes.observe(b)
  +i = U32.to_nat(j)
  same : {Bytes.observe(lh) == Bytes.observe(rh) : String} = (
    %Equal.sym(String, Bytes.observe(lh), String.drop(Bytes.observe(whole), i), left_text) : {_ == Bytes.observe(rh) : String}
    %Equal.sym(String, Bytes.observe(whole), s ++ t, both) : {String.drop(_, i) == Bytes.observe(rh) : String}
    %Equal.sym(String, Bytes.observe(rh), Bytes.observe(Slice.drop(a, j)) ++ t, right_text) : {String.drop(s ++ t, i) == _ : String}
    %Equal.sym(String, Bytes.observe(Slice.drop(a, j)), String.drop(s, i), old) : {String.drop(s ++ t, i) == _ ++ t : String}
    Text.dropped(i, s, t, inside))
  Bytes.ext(lh, rh, left_valid, right_valid, bound,
    Bytes.room_le(Bytes.count(lh), Bytes.count(whole), bound, Slice.size_le(whole, j, 4294967295), left_fit),
    (%Equal.sym(Nat, Bytes.count(rh), Nat.add(Bytes.count(Slice.drop(a, j)), Bytes.count(b)), right_size) : Bytes.room(_, bound); right_fit), wide, same)

def with_old(+a: Bytes.View, +b: Bytes.View, +j: U32, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +hb: Bytes.Canonical(b),
    +fit: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound), inside: N.le(U32.to_nat(j), String.length(Bytes.observe(a))),
    old: Slice.DropFacts(a, j), both: Bytes.Facts(a, b)) ->
    {Bytes.wire(Slice.drop(Bytes.append(a, b), j)) == Bytes.wire(Bytes.append(Slice.drop(a, j), b)) : B.Bytes}:
  (old_text, old_valid) = old
  (whole_size, (whole_text, whole_valid)) = both
  +whole = Bytes.append(a, b)
  +r = Slice.drop(a, j)
  +ra : Bytes.room(Bytes.count(whole), bound) =
    (%Equal.sym(Nat, Bytes.count(whole), Nat.add(Bytes.count(a), Bytes.count(b)), whole_size) : Bytes.room(_, bound); fit)
  +rr : Bytes.room(Nat.add(Bytes.count(r), Bytes.count(b)), bound) = Bytes.room_le(Nat.add(Bytes.count(r), Bytes.count(b)), Nat.add(Bytes.count(a), Bytes.count(b)),
    bound, N.add_le_add_right(Bytes.count(r), Bytes.count(a), Bytes.count(b), Slice.size_le(a, j, 4294967295)), fit)
  joined(a, b, j, bound, wide, ra, rr, inside, whole_text, old_text, Slice.drop_facts(whole, j, bound, whole_valid, ra, wide), Bytes.facts(r, b, bound, old_valid, hb, rr, wide))

def append(+a: Bytes.View, +b: Bytes.View, +j: U32, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b),
    +fit: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound), inside: N.le(U32.to_nat(j), Bytes.count(a))) ->
    {Bytes.wire(Slice.drop(Bytes.append(a, b), j)) == B.append(Bytes.wire(Slice.drop(a, j)), Bytes.wire(b)) : B.Bytes}:
  +n = Bytes.count(a)
  +m = Bytes.count(b)
  +ar = Bytes.room_le(n, Nat.add(n, m), bound, N.le_add_right(n, m), fit)
  +in_text : N.le(U32.to_nat(j), String.length(Bytes.observe(a))) = (
    %Equal.sym(Nat, String.length(Bytes.observe(a)), n, Bytes.visible_length(a, bound, ha, ar, wide)) : N.le(U32.to_nat(j), _)
    inside)
  %Equal.sym(B.Bytes, B.append(Bytes.wire(Slice.drop(a, j)), Bytes.wire(b)), Bytes.wire(Bytes.append(Slice.drop(a, j), b)), Bytes.bridge(Slice.drop(a, j), b)) :
    {Bytes.wire(Slice.drop(Bytes.append(a, b), j)) == _ : B.Bytes}
  with_old(a, b, j, bound, wide, hb, fit, in_text, Slice.drop_facts(a, j, bound, ha, ar, wide), Bytes.facts(a, b, bound, ha, hb, fit, wide))
