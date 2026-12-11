import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Str
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice

def room(+v: Bytes.View, +j: U32, +bound: Nat, fit: Bytes.room(Bytes.count(v), bound)) -> Bytes.room(Bytes.count(Slice.drop(v, j)), bound):
  Bytes.room_le(Bytes.count(Slice.drop(v, j)), Bytes.count(v), bound, Slice.size_le(v, j, 4294967295), fit)

def facts(+v: Bytes.View, +j: U32, +bound: Nat, +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    h: Slice.DropFacts(v, j)) -> {Bytes.count(Slice.drop(v, j)) == Nat.sub(Bytes.count(v), U32.to_nat(j)) : Nat}:
  (e, clean) = h
  +t = Slice.drop(v, j)
  +s = Bytes.observe(v)
  +k = U32.to_nat(j)
  %Bytes.visible_length(t, bound, clean, room(v, j, bound, fit), wide) : {_ == Nat.sub(Bytes.count(v), k) : Nat}
  %Equal.sym(String, Bytes.observe(t), String.drop(s, k), e) : {String.length(_) == Nat.sub(Bytes.count(v), k) : Nat}
  %Equal.sym(String, String.drop(s, k), Lane.drop_s(k, s), Str.drop_bridge(s, k)) : {String.length(_) == Nat.sub(Bytes.count(v), k) : Nat}
  %Bytes.visible_length(v, bound, valid, fit, wide) : {String.length(Lane.drop_s(k, s)) == Nat.sub(_, k) : Nat}
  Model.length_drop(k, s)

def remaining(+v: Bytes.View, +j: U32, +bound: Nat, +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n))) ->
    {Bytes.count(Slice.drop(v, j)) == Nat.sub(Bytes.count(v), U32.to_nat(j)) : Nat}:
  facts(v, j, bound, valid, fit, wide, Slice.drop_facts(v, j, bound, valid, fit, wide))
