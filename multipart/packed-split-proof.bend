import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./keep-proof.bend as Keep

import ./suffix-proof.bend as Text
def combine(+v: Bytes.View, +head: Bytes.View, +tail: Bytes.View, +bound: Nat, +clean: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), +total: {Nat.add(Bytes.count(head), Bytes.count(tail)) == Bytes.count(v) : Nat},
    text: {Bytes.observe(head) ++ Bytes.observe(tail) == Bytes.observe(v) : String}, facts: Bytes.Facts(head, tail)) ->
    {B.append(Bytes.wire(head), Bytes.wire(tail)) == Bytes.wire(v) : B.Bytes}:
  (len, (joined, canon)) = facts
  +a = Bytes.append(head, tail)
  %Equal.sym(B.Bytes, B.append(Bytes.wire(head), Bytes.wire(tail)), Bytes.wire(a), Bytes.bridge(head, tail)) : {_ == Bytes.wire(v) : B.Bytes}
  Bytes.ext(a, v, canon, clean, bound,
    (%Equal.sym(Nat, Bytes.count(a), Nat.add(Bytes.count(head), Bytes.count(tail)), len) : Bytes.room(_, bound);
     %Equal.sym(Nat, Nat.add(Bytes.count(head), Bytes.count(tail)), Bytes.count(v), total) : Bytes.room(_, bound); fit), fit, wide,
    Equal.trans(String, Bytes.observe(a), Bytes.observe(head) ++ Bytes.observe(tail), Bytes.observe(v), joined, text))

def close(+v: Bytes.View, +head: Bytes.View, +tail: Bytes.View, +bound: Nat, +clean: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), +lh: Bytes.Canonical(head), +lt: Bytes.Canonical(tail), rh: Bytes.room(Bytes.count(head), bound), rt: Bytes.room(Bytes.count(tail), bound),
    +text: {Bytes.observe(head) ++ Bytes.observe(tail) == Bytes.observe(v) : String}) ->
    {B.append(Bytes.wire(head), Bytes.wire(tail)) == Bytes.wire(v) : B.Bytes}:
  +h = Bytes.observe(head)
  +t = Bytes.observe(tail)
  +total : {Nat.add(Bytes.count(head), Bytes.count(tail)) == Bytes.count(v) : Nat} = (
    %Bytes.visible_length(head, bound, lh, rh, wide) : {Nat.add(_, Bytes.count(tail)) == Bytes.count(v) : Nat}
    %Bytes.visible_length(tail, bound, lt, rt, wide) : {Nat.add(String.length(h), _) == Bytes.count(v) : Nat}
    %Packed.length_append(h, t) : {_ == Bytes.count(v) : Nat}
    %Equal.sym(String, h ++ t, Bytes.observe(v), text) : {String.length(_) == Bytes.count(v) : Nat}
    Bytes.visible_length(v, bound, clean, fit, wide))
  combine(v, head, tail, bound, clean, fit, wide, total, text,
    Bytes.facts(head, tail, bound, lh, lt, (%Equal.sym(Nat, Nat.add(Bytes.count(head), Bytes.count(tail)), Bytes.count(v), total) : Bytes.room(_, bound); fit), wide))

def pieces(+v: Bytes.View, +j: U32, +bound: Nat, +clean: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)),
    a: {Bytes.observe(Slice.slice(v, 0, j)) == String.take(String.drop(Bytes.observe(v), 0n), U32.to_nat(j)) : String} & Bytes.Canonical(Slice.slice(v, 0, j)),
    b: Slice.DropFacts(v, j)) ->
    {B.append(Bytes.wire(Slice.slice(v, 0, j)), Bytes.wire(Slice.drop(v, j))) == Bytes.wire(v) : B.Bytes}:
  (th, ch) = a
  (tt, ct) = b
  +head = Slice.slice(v, 0, j)
  +tail = Slice.drop(v, j)
  text : {Bytes.observe(head) ++ Bytes.observe(tail) == Bytes.observe(v) : String} = (
    %Equal.sym(String, Bytes.observe(head), String.take(String.drop(Bytes.observe(v), 0n), U32.to_nat(j)), th) : {_ ++ Bytes.observe(tail) == Bytes.observe(v) : String}
    %Equal.sym(String, Bytes.observe(tail), String.drop(Bytes.observe(v), U32.to_nat(j)), tt) : {String.take(String.drop(Bytes.observe(v), 0n), U32.to_nat(j)) ++ _ == Bytes.observe(v) : String}
    Keep.text_parts(v, j))
  close(v, head, tail, bound, clean, fit, wide, ch, ct,
    Bytes.room_le(Bytes.count(head), Bytes.count(v), bound, Slice.size_le(v, 0, j), fit),
    Bytes.room_le(Bytes.count(tail), Bytes.count(v), bound, Slice.size_le(v, j, 4294967295), fit), text)

def split(+v: Bytes.View, +j: U32, +bound: Nat, +clean: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n))) ->
    {B.append(Bytes.wire(Slice.slice(v, 0, j)), Bytes.wire(Slice.drop(v, j))) == Bytes.wire(v) : B.Bytes}:
  pieces(v, j, bound, clean, fit, wide, Slice.window(v, 0, j, bound, clean, fit, wide), Slice.drop_facts(v, j, bound, clean, fit, wide))

def prefix_match(+a: Bytes.View, +b: Bytes.View, +j: U32, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    fa: Bytes.room(Bytes.count(a), bound), fb: Bytes.room(Bytes.count(Bytes.append(a, b)), bound),
    span: N.le(U32.to_nat(j), String.length(Bytes.observe(a))), joined: {Bytes.observe(Bytes.append(a, b)) == Bytes.observe(a) ++ Bytes.observe(b) : String},
    short: {Bytes.observe(Slice.slice(a, 0, j)) == String.take(String.drop(Bytes.observe(a), 0n), U32.to_nat(j)) : String} & Bytes.Canonical(Slice.slice(a, 0, j)),
    long: {Bytes.observe(Slice.slice(Bytes.append(a, b), 0, j)) == String.take(String.drop(Bytes.observe(Bytes.append(a, b)), 0n), U32.to_nat(j)) : String} &
      Bytes.Canonical(Slice.slice(Bytes.append(a, b), 0, j))) ->
    {Bytes.wire(Slice.slice(Bytes.append(a, b), 0, j)) == Bytes.wire(Slice.slice(a, 0, j)) : B.Bytes}:
  (old, old_ok) = short
  (new, new_ok) = long
  +v = Bytes.append(a, b)
  +lhs = Slice.slice(v, 0, j)
  +rhs = Slice.slice(a, 0, j)
  +k = U32.to_nat(j)
  +s = Bytes.observe(a)
  +t = Bytes.observe(b)
  same : {Bytes.observe(lhs) == Bytes.observe(rhs) : String} = (
    %Equal.sym(String, Bytes.observe(lhs), String.take(String.drop(Bytes.observe(v), 0n), k), new) : {_ == Bytes.observe(rhs) : String}
    %Equal.sym(String, Bytes.observe(rhs), String.take(String.drop(s, 0n), k), old) : {String.take(String.drop(Bytes.observe(v), 0n), k) == _ : String}
    %Equal.sym(String, Bytes.observe(v), s ++ t, joined) : {String.take(String.drop(_, 0n), k) == String.take(String.drop(s, 0n), k) : String}
    Text.stable_span(s, t, 0n, k, span))
  Bytes.ext(lhs, rhs, new_ok, old_ok, bound,
    Bytes.room_le(Bytes.count(lhs), Bytes.count(v), bound, Slice.size_le(v, 0, j), fb),
    Bytes.room_le(Bytes.count(rhs), Bytes.count(a), bound, Slice.size_le(a, 0, j), fa), wide, same)

def prefix_given(+a: Bytes.View, +b: Bytes.View, +j: U32, +bound: Nat, +ha: Bytes.Canonical(a), +wide: N.le(bound, L.pow2(32n)),
    +fit: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound), inside: N.le(U32.to_nat(j), Bytes.count(a)), both: Bytes.Facts(a, b)) ->
    {Bytes.wire(Slice.slice(Bytes.append(a, b), 0, j)) == Bytes.wire(Slice.slice(a, 0, j)) : B.Bytes}:
  (len, (text, valid)) = both
  +v = Bytes.append(a, b)
  +fa = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), fit)
  +fb : Bytes.room(Bytes.count(v), bound) = (%Equal.sym(Nat, Bytes.count(v), Nat.add(Bytes.count(a), Bytes.count(b)), len) : Bytes.room(_, bound); fit)
  prefix_match(a, b, j, bound, wide, fa, fb,
    (%Equal.sym(Nat, String.length(Bytes.observe(a)), Bytes.count(a), Bytes.visible_length(a, bound, ha, fa, wide)) : N.le(U32.to_nat(j), _); inside), text,
    Slice.window(a, 0, j, bound, ha, fa, wide), Slice.window(v, 0, j, bound, valid, fb, wide))

def prefix_stable(+a: Bytes.View, +b: Bytes.View, +j: U32, +bound: Nat, +ha: Bytes.Canonical(a), hb: Bytes.Canonical(b),
    +wide: N.le(bound, L.pow2(32n)), +fit: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound), inside: N.le(U32.to_nat(j), Bytes.count(a))) ->
    {Bytes.wire(Slice.slice(Bytes.append(a, b), 0, j)) == Bytes.wire(Slice.slice(a, 0, j)) : B.Bytes}:
  prefix_given(a, b, j, bound, ha, wide, fit, inside, Bytes.facts(a, b, bound, ha, hb, fit, wide))
