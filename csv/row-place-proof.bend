import Base
import ./field-width-proof.bend as Width
import ./field-window-proof.bend as F
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Place(+len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32, +pre: String, +tail: String) -> Data:
  +Sigma<{U32.to_nat(i) == String.length(pre) : Nat}, _ =>
  +Sigma<{U32.to_nat(len) == String.length(pre ++ tail) : Nat}, _ =>
  +Sigma<{Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}) == pre ++ tail : String}, _ =>
    N.lt(Nat.add(U32.to_nat(len), 3n), lim)>>>

def rewrite(+len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32, +pre: String, +a: String, +b: String,
    eq: {a == b : String}, got: Place(len, t, lim, i, pre, a)) -> Place(len, t, lim, i, pre, b):
  %eq : Place(len, t, lim, i, pre, _)
  got

def field.end(+i: U32, +len: U32, +pre: String, +part: String, +tail: String, +lim: Nat,
    +at: {U32.to_nat(i) == String.length(pre) : Nat}, +total: {U32.to_nat(len) == String.length(pre ++ (part ++ tail)) : Nat},
    +bound: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +hu: N.le(lim, L.pow2(32n))) ->
    {U32.to_nat(Packed.advance(String.length(part), i)) == Nat.add(U32.to_nat(i), String.length(part)) : Nat}:
  +pos = U32.to_nat(i)
  +n = String.length(part)
  +full : N.lt(String.length(pre ++ (part ++ tail)), lim) = (%total : N.lt(_, lim);
    N.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), lim, N.le_add_right(U32.to_nat(len), 3n), bound))
  F.advance(n, i, lim, hu, (%Equal.sym(Nat, pos, String.length(pre), at) : N.lt(Nat.add(_, n), lim); F.prefix.fit(pre, part, tail, lim, full)))

def extent(+pre: String, +part: String, +tail: String, +len: U32,
    total: {U32.to_nat(len) == String.length(pre ++ (part ++ tail)) : Nat}) ->
    N.le(Nat.add(String.length(pre), String.length(part)), U32.to_nat(len)):
  %Equal.sym(Nat, Nat.add(String.length(pre), String.length(part)), String.length(pre ++ part),
    Equal.sym(Nat, String.length(pre ++ part), Nat.add(String.length(pre), String.length(part)), Packed.length_append(pre, part))) : N.le(_, U32.to_nat(len))
  %Equal.sym(Nat, U32.to_nat(len), String.length(pre ++ (part ++ tail)), total) : N.le(String.length(pre ++ part), _)
  %Packed.append_assoc(pre, part, tail) : N.le(String.length(pre ++ part), String.length(_))
  Width.append.left(pre ++ part, tail)

def move(+i: U32, +len: U32, +t: T.Tree<U32>, +pre: String, +part: String, +tail: String, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +got: Place(len, t, lim, i, pre, part ++ tail)) ->
    Place(len, t, lim, Packed.advance(String.length(part), i), pre ++ part, tail):
  (+at, +total, +text, +bound) = got
  +n = String.length(part)
  +pos = U32.to_nat(i)
  +j = Packed.advance(n, i)
  +end_pos : {U32.to_nat(j) == String.length(pre ++ part) : Nat} =
    (%Equal.sym(Nat, String.length(pre ++ part), Nat.add(String.length(pre), n), Packed.length_append(pre, part)) : {U32.to_nat(j) == _ : Nat};
      %at : {U32.to_nat(j) == Nat.add(_, n) : Nat};
      field.end(i, len, pre, part, tail, lim, at, total, bound, hu))
  +assoc = Packed.append_assoc(pre, part, tail)
  (end_pos, (%Equal.sym(String, (pre ++ part) ++ tail, pre ++ (part ++ tail), assoc) : {U32.to_nat(len) == String.length(_) : Nat}; total),
    (%Equal.sym(String, (pre ++ part) ++ tail, pre ++ (part ++ tail), assoc) : {Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}) == _ : String}; text), bound)
