import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/slice-proof.bend as Str
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./parser-step-proof.bend as Step
import ./suffix-proof.bend as Text
import ./decode-start-proof.bend as Word

def kind(+v: Bytes.View, +i: U32, +dlen: U32) -> U32:
  Mp.suffix.win(Step.text_of(v, U32.add(i, dlen), 64))

def kind_span(+a: Bytes.View, +b: Bytes.View, +i: U32, +dlen: U32, +bound: Nat,
    +valid: Bytes.Canonical(a), +fit: Bytes.room(Bytes.count(a), bound), +wide: N.le(bound, L.pow2(32n)),
    inside: N.le(U32.to_nat(U32.add(i, dlen)), String.length(Bytes.observe(a))),
    full: {Bytes.observe(Bytes.append(a, b)) == Bytes.observe(a) ++ Bytes.observe(b) : String},
    known: Text.Decided(kind(a, i, dlen))) ->
    {kind(Bytes.append(a, b), i, dlen) == kind(a, i, dlen) : U32}:
  +s = Bytes.observe(a)
  +t = Bytes.observe(b)
  +n = String.length(s)
  +j = U32.to_nat(U32.add(i, dlen))
  +tail = String.drop(s, j)
  +l = String.length(tail)
  +tail_len : {l == Nat.sub(n, j) : Nat} = (
    %Equal.sym(String, tail, Lane.drop_s(j, s), Str.drop_bridge(s, j)) : {String.length(_) == Nat.sub(n, j) : Nat}
    Model.length_drop(j, s))
  +ln : N.le(l, Bytes.count(a)) = (
    %Equal.sym(Nat, l, Nat.sub(n, j), tail_len) : N.le(_, Bytes.count(a))
    %Bytes.visible_length(a, bound, valid, fit, wide) : N.le(Nat.sub(n, j), _)
    N.sub_le(n, j))
  lt : N.lt(l, bound) = N.lt_of_le_of_lt(l, Nat.add(Bytes.count(a), 3n), bound,
    N.le_trans(l, Bytes.count(a), Nat.add(Bytes.count(a), 3n), ln, N.le_add_right(Bytes.count(a), 3n)), fit)
  %Equal.sym(String, Bytes.observe(Bytes.append(a, b)), s ++ t, full) :
    {Mp.suffix.win(String.take(String.drop(_, j), 64n)) == kind(a, i, dlen) : U32}
  %Equal.sym(String, String.drop(s ++ t, j), tail ++ t, Text.dropped(j, s, t, inside)) :
    {Mp.suffix.win(String.take(_, 64n)) == kind(a, i, dlen) : U32}
  Text.clipped_ext(Nat.is_lt(l, 64n), tail, t, {==}, Word.count(tail, bound, wide, lt), known)

def stable_facts(+a: Bytes.View, +b: Bytes.View, +i: U32, +dlen: U32, +bound: Nat, +old: Bytes.Canonical(a), +fit: Bytes.room(Bytes.count(a), bound),
    +wide: N.le(bound, L.pow2(32n)), room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    inside: N.le(U32.to_nat(U32.add(i, dlen)), Bytes.count(a)),
    known: Text.Decided(kind(a, i, dlen)), both: Bytes.Facts(a, b)) ->
    {Mp.suffix.at(Bytes.wire(Bytes.append(a, b)), i, dlen) == (Bytes.wire(Bytes.append(a, b)), kind(a, i, dlen)) : B.Bytes & U32}:
  (size, (text, canonical)) = both
  +v = Bytes.append(a, b)
  pos : N.le(U32.to_nat(U32.add(i, dlen)), String.length(Bytes.observe(a))) = (
    %Equal.sym(Nat, String.length(Bytes.observe(a)), Bytes.count(a), Bytes.visible_length(a, bound, old, fit, wide)) : N.le(U32.to_nat(U32.add(i, dlen)), _)
    inside)
  eq = kind_span(a, b, i, dlen, bound, old, fit, wide, pos, text, known)
  %eq : {Mp.suffix.at(Bytes.wire(v), i, dlen) == (Bytes.wire(v), _) : B.Bytes & U32}
  Step.suffix(v, i, dlen, bound, canonical,
    (%Equal.sym(Nat, Bytes.count(v), Nat.add(Bytes.count(a), Bytes.count(b)), size) : Bytes.room(_, bound); room), wide)

def stable(+a: Bytes.View, +b: Bytes.View, +i: U32, +dlen: U32, +bound: Nat, +ha: Bytes.Canonical(a), hb: Bytes.Canonical(b),
    +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    inside: N.le(U32.to_nat(U32.add(i, dlen)), Bytes.count(a)), known: Text.Decided(kind(a, i, dlen))) ->
    {Mp.suffix.at(Bytes.wire(Bytes.append(a, b)), i, dlen) == (Bytes.wire(Bytes.append(a, b)), kind(a, i, dlen)) : B.Bytes & U32}:
  +old = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), room)
  stable_facts(a, b, i, dlen, bound, ha, old, wide, room, inside, known, Bytes.facts(a, b, bound, ha, hb, room, wide))
