import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Str
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice

def Rest(+v: Bytes.View, +at: U32, +tail: String, +bound: Nat) -> Type:
  {Bytes.observe(Slice.drop(v, at)) == tail : String} & Bytes.Canonical(Slice.drop(v, at)) & Bytes.room(Bytes.count(Slice.drop(v, at)), bound)

def use_rest(-A: Type, +v: Bytes.View, +at: U32, +tail: String, +bound: Nat, h: Rest(v, at, tail, bound),
    f: {Bytes.observe(Slice.drop(v, at)) == tail : String} -> Bytes.Canonical(Slice.drop(v, at)) ->
      Bytes.room(Bytes.count(Slice.drop(v, at)), bound) -> A) -> A:
  match h:
    case Tuple{text, Tuple{clean, fit}}: f(text, clean, fit)

def strip(+v: Bytes.View, +at: U32, +prefix: String, +tail: String,
    seen: {Bytes.observe(v) == prefix ++ tail : String}, pos: {U32.to_nat(at) == String.length(prefix) : Nat}) ->
    {String.drop(Bytes.observe(v), U32.to_nat(at)) == tail : String}:
  +n = String.length(prefix)
  %Equal.sym(String, Bytes.observe(v), prefix ++ tail, seen) : {String.drop(_, U32.to_nat(at)) == tail : String}
  %Equal.sym(Nat, U32.to_nat(at), n, pos) : {String.drop(prefix ++ tail, _) == tail : String}
  %Equal.sym(String, String.drop(prefix ++ tail, n), Lane.drop_s(n, prefix ++ tail), Str.drop_bridge(prefix ++ tail, n)) : {_ == tail : String}
  Model.drop_append_len(prefix, tail)

def observed(+v: Bytes.View, +at: U32, +prefix: String, +tail: String, +bound: Nat,
    fit: Bytes.room(Bytes.count(v), bound), seen: {Bytes.observe(v) == prefix ++ tail : String},
    pos: {U32.to_nat(at) == String.length(prefix) : Nat}, facts: Slice.DropFacts(v, at)) -> Rest(v, at, tail, bound):
  (text, clean) = facts
  +next = Slice.drop(v, at)
  result = Equal.trans(String, Bytes.observe(next), String.drop(Bytes.observe(v), U32.to_nat(at)), tail, text,
    strip(v, at, prefix, tail, seen, pos))
  (result, (clean, Bytes.room_le(Bytes.count(next), Bytes.count(v), bound, Slice.size_le(v, at, 4294967295), fit)))

def suffix(+v: Bytes.View, +at: U32, +prefix: String, +tail: String, +bound: Nat,
    valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    seen: {Bytes.observe(v) == prefix ++ tail : String}, pos: {U32.to_nat(at) == String.length(prefix) : Nat}) -> Rest(v, at, tail, bound):
  observed(v, at, prefix, tail, bound, fit, seen, pos, Slice.drop_facts(v, at, bound, valid, fit, wide))

def append_bound(+v: Bytes.View, +p: String, +s: String, +bound: Nat,
    seen: {Bytes.observe(v) == p ++ s : String}, size: {String.length(Bytes.observe(v)) == Bytes.count(v) : Nat}, fit: Bytes.room(Bytes.count(v), bound)) ->
    N.lt(String.length(p), bound):
  +n = Bytes.count(v)
  +k = String.length(p)
  +limit : N.le(k, n) = (
    %size : N.le(k, _)
    %Equal.sym(String, Bytes.observe(v), p ++ s, seen) : N.le(k, String.length(_))
    %Equal.sym(Nat, String.length(p ++ s), Nat.add(k, String.length(s)), Packed.length_append(p, s)) : N.le(k, _)
    N.le_add_right(k, String.length(s)))
  N.lt_of_le_of_lt(k, Nat.add(n, 3n), bound, N.le_trans(k, n, Nat.add(n, 3n), limit, N.le_add_right(n, 3n)), fit)

def add_position(+v: Bytes.View, +i: U32, +j: U32, +a: String, +b: String, +tail: String, +bound: Nat,
    seen: {Bytes.observe(v) == (a ++ b) ++ tail : String}, size: {String.length(Bytes.observe(v)) == Bytes.count(v) : Nat},
    fit: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    pos: {U32.to_nat(i) == String.length(a) : Nat}, width: {U32.to_nat(j) == String.length(b) : Nat}) ->
    {U32.to_nat(U32.add(i, j)) == String.length(a ++ b) : Nat}:
  +k = String.length(a ++ b)
  +eq : {Nat.add(U32.to_nat(i), U32.to_nat(j)) == k : Nat} = (
    %Equal.sym(Nat, U32.to_nat(i), String.length(a), pos) : {Nat.add(_, U32.to_nat(j)) == k : Nat}
    %Equal.sym(Nat, U32.to_nat(j), String.length(b), width) : {Nat.add(String.length(a), _) == k : Nat}
    Equal.sym(Nat, k, Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)))
  +small = N.lt_of_lt_of_le(k, bound, L.pow2(32n), append_bound(v, a ++ b, tail, bound, seen, size, fit), wide)
  %eq : {U32.to_nat(U32.add(i, j)) == _ : Nat}
  L.u32_add_nat(i, j, (%Equal.sym(Nat, Nat.add(U32.to_nat(i), U32.to_nat(j)), k, eq) : N.lt(_, L.pow2(32n)); small))
