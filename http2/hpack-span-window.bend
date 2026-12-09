import Base
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def fit.text(+before: String, +piece: String, +after: String) ->
    MNat.le(Nat.add(String.length(piece), String.length(before)), String.length(before ++ (piece ++ after))):
  +a = String.length(before)
  +b = String.length(piece)
  +c = String.length(after)
  %Equal.sym(Nat, String.length(before ++ (piece ++ after)), Nat.add(a, String.length(piece ++ after)), Packed.length_append(before, piece ++ after)) :
    MNat.le(Nat.add(b, a), _)
  %Equal.sym(Nat, String.length(piece ++ after), Nat.add(b, c), Packed.length_append(piece, after)) :
    MNat.le(Nat.add(b, a), Nat.add(a, _))
  %MNat.add_comm(a, b) : MNat.le(_, Nat.add(a, Nat.add(b, c)))
  %MNat.add_assoc(a, b, c) : MNat.le(Nat.add(a, b), _)
  MNat.le_add_right(Nat.add(a, b), c)

def fit(+len: U32, +i: U32, +before: String, +piece: String, +after: String,
    start: {U32.to_nat(i) == String.length(before) : Nat}, size: {String.length(before ++ (piece ++ after)) == U32.to_nat(len) : Nat}) ->
    MNat.le(Nat.add(String.length(piece), U32.to_nat(i)), U32.to_nat(len)):
  %size : MNat.le(Nat.add(String.length(piece), U32.to_nat(i)), _)
  %Equal.sym(Nat, U32.to_nat(i), String.length(before), start) : MNat.le(Nat.add(String.length(piece), _), String.length(before ++ (piece ++ after)))
  fit.text(before, piece, after)

def after(+i: U32, +before: String, +piece: String,
    start: {U32.to_nat(i) == String.length(before) : Nat}, advanced: {U32.to_nat(Packed.advance(String.length(piece), i)) == Nat.add(String.length(piece), U32.to_nat(i)) : Nat}) ->
    {U32.to_nat(Packed.advance(String.length(piece), i)) == String.length(before ++ piece) : Nat}:
  +a = String.length(before)
  +b = String.length(piece)
  %Equal.sym(Nat, String.length(before ++ piece), Nat.add(a, b), Packed.length_append(before, piece)) : {U32.to_nat(Packed.advance(b, i)) == _ : Nat}
  %MNat.add_comm(b, a) : {U32.to_nat(Packed.advance(b, i)) == _ : Nat}
  %start : {U32.to_nat(Packed.advance(b, i)) == Nat.add(b, _) : Nat}
  advanced

def after.span(+len: U32, +i: U32, +before: String, +piece: String, +limit: Nat,
    start: {U32.to_nat(i) == String.length(before) : Nat}, fit: MNat.le(Nat.add(String.length(piece), U32.to_nat(i)), U32.to_nat(len)),
    bound: MNat.lt(U32.to_nat(len), limit), width: MNat.le(limit, Lemmas.pow2(32n))) ->
    {U32.to_nat(Packed.advance(String.length(piece), i)) == String.length(before ++ piece) : Nat}:
  +k = String.length(piece)
  after(i, before, piece, start, Packed.advance_nat(k, i, limit, width,
    MNat.lt_of_le_of_lt(Nat.add(k, U32.to_nat(i)), U32.to_nat(len), limit, fit, bound)))

def fit.swap(+a: Nat, +b: Nat, +n: Nat, fit: MNat.le(Nat.add(a, b), n)) -> MNat.le(Nat.add(b, a), n):
  %MNat.add_comm(a, b) : MNat.le(_, n)
  fit

def fit.count(+len: U32, +i: U32, +count: U32, +piece: String,
    count_eq: {String.length(piece) == U32.to_nat(count) : Nat}, fit: MNat.le(Nat.add(String.length(piece), U32.to_nat(i)), U32.to_nat(len))) ->
    MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(count)), U32.to_nat(len)):
  %count_eq : MNat.le(Nat.add(U32.to_nat(i), _), U32.to_nat(len))
  fit.swap(String.length(piece), U32.to_nat(i), U32.to_nat(len), fit)

def skip(+len: U32, +i: U32, +count: U32, +piece: String, +limit: Nat,
    +count_eq: {String.length(piece) == U32.to_nat(count) : Nat}, fit: MNat.le(Nat.add(String.length(piece), U32.to_nat(i)), U32.to_nat(len)),
    bound: MNat.lt(U32.to_nat(len), limit), width: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Packed.advance(String.length(piece), i) == U32.add(i, count) : U32}:
  +inside : MNat.lt(Nat.add(U32.to_nat(count), U32.to_nat(i)), limit) = (
    %count_eq : MNat.lt(Nat.add(_, U32.to_nat(i)), limit)
    MNat.lt_of_le_of_lt(Nat.add(String.length(piece), U32.to_nat(i)), U32.to_nat(len), limit, fit, bound))
  %Equal.sym(Nat, String.length(piece), U32.to_nat(count), count_eq) : {Packed.advance(_, i) == U32.add(i, count) : U32}
  Packed.advance_index(i, count, limit, inside, width)
