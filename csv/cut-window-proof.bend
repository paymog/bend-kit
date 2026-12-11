import Base
import ./field-window-proof.bend as F
import ./split-pieces-proof.bend as Raw
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def diff(+a: U32, +b: U32, +d: Nat, eq: {U32.to_nat(a) == Nat.add(U32.to_nat(b), d) : Nat}) -> {U32.to_nat(U32.sub(a, b)) == d : Nat}:
  F.length(b, a, d, eq)

def between(+j: U32, +m: U32, +end: U32, +count: Nat, h: {U32.to_nat(end) == Nat.add(U32.to_nat(j), Nat.add(U32.to_nat(m), count)) : Nat}) ->
  {U32.to_nat(U32.sub(U32.sub(end, j), m)) == count : Nat}:
  diff(U32.sub(end, j), m, count, diff(end, j, Nat.add(U32.to_nat(m), count), h))

def end.sum(+j: U32, +m: U32, +end: U32, +count: Nat, +limit: Nat, +same: {U32.to_nat(end) == Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(m)), count) : Nat},
  fits: N.lt(U32.to_nat(end), limit)) ->
  N.lt(Nat.add(U32.to_nat(j), U32.to_nat(m)), limit):
  +pos = Nat.add(U32.to_nat(j), U32.to_nat(m))
  N.lt_of_le_of_lt(pos, Nat.add(pos, count), limit, N.le_add_right(pos, count), (%same : N.lt(_, limit); fits))

def raw.at(+pre: String, +field: String, +post: String, +start: U32, +size: U32,
  at: {U32.to_nat(start) == String.length(pre) : Nat}, len: {U32.to_nat(size) == String.length(field) : Nat}) ->
  {Raw.Raw(pre ++ (field ++ post), start, size) == field : String}:
  %Equal.sym(Nat, U32.to_nat(start), String.length(pre), at) : {String.take(String.drop(pre ++ (field ++ post), _), U32.to_nat(size)) == field : String}
  %Equal.sym(Nat, U32.to_nat(size), String.length(field), len) : {String.take(String.drop(pre ++ (field ++ post), String.length(pre)), _) == field : String}
  F.text(pre, field, post)

def start.add(+j: U32, +m: U32, +limit: Nat, h: N.lt(Nat.add(U32.to_nat(j), U32.to_nat(m)), limit), fit: N.le(limit, L.pow2(32n))) ->
  {U32.to_nat(U32.add(j, m)) == Nat.add(U32.to_nat(j), U32.to_nat(m)) : Nat}:
  L.u32_add_nat(j, m, N.lt_of_lt_of_le(Nat.add(U32.to_nat(j), U32.to_nat(m)), limit, L.pow2(32n), h, fit))

def raw.closed(+pre: String, +field: String, +post: String, +j: U32, +m: U32, +end: U32,
  a: {Nat.add(U32.to_nat(j), U32.to_nat(m)) == String.length(pre) : Nat},
  last: {U32.to_nat(end) == Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(m)), String.length(field)) : Nat},
  pos: {U32.to_nat(U32.add(j, m)) == Nat.add(U32.to_nat(j), U32.to_nat(m)) : Nat}) ->
  {Raw.Raw(pre ++ (field ++ post), U32.add(j, m), U32.sub(U32.sub(end, j), m)) == field : String}:
  +p = Nat.add(U32.to_nat(j), U32.to_nat(m))
  +n = String.length(field)
  raw.at(pre, field, post, U32.add(j, m), U32.sub(U32.sub(end, j), m),
    Equal.trans(Nat, U32.to_nat(U32.add(j, m)), p, String.length(pre), pos, a),
    between(j, m, end, n, Equal.trans(Nat, U32.to_nat(end), Nat.add(p, n), Nat.add(U32.to_nat(j), Nat.add(U32.to_nat(m), n)), last,
      N.add_assoc(U32.to_nat(j), U32.to_nat(m), n))))

def raw(+pre: String, +field: String, +post: String, +j: U32, +m: U32, +end: U32, +limit: Nat,
  +a: {Nat.add(U32.to_nat(j), U32.to_nat(m)) == String.length(pre) : Nat},
  eq: {U32.to_nat(end) == Nat.add(String.length(pre), String.length(field)) : Nat},
  endfits: N.lt(U32.to_nat(end), limit), limitfits: N.le(limit, L.pow2(32n))) ->
  {Raw.Raw(pre ++ (field ++ post), U32.add(j, m), U32.sub(U32.sub(end, j), m)) == field : String}:
  +p = Nat.add(U32.to_nat(j), U32.to_nat(m))
  +n = String.length(field)
  +last : {U32.to_nat(end) == Nat.add(p, n) : Nat} = (%a : {U32.to_nat(end) == Nat.add(_, n) : Nat}; eq)
  raw.closed(pre, field, post, j, m, end, a, last, start.add(j, m, limit, end.sum(j, m, end, n, limit, last, endfits), limitfits))
