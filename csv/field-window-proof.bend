import Base
import ./span-readback-proof.bend as Span
import ../bytes/append-proof.bend as P
import ../bytes/slice-proof.bend as S
import ../bytes/canonical-model.bend as M
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def text(+pre: String, +field: String, +post: String) ->
  {String.take(String.drop(pre ++ (field ++ post), String.length(pre)), String.length(field)) == field : String}:
  %Equal.sym(String, String.take(String.drop(pre ++ (field ++ post), String.length(pre)), String.length(field)),
    M.take_s(String.length(field), Lane.drop_s(String.length(pre), pre ++ (field ++ post))), S.window_bridge(pre ++ (field ++ post), String.length(pre), String.length(field))) :
    {_ == field : String}
  %Equal.sym(String, Lane.drop_s(String.length(pre), pre ++ (field ++ post)), field ++ post, M.drop_append_len(pre, field ++ post)) :
    {M.take_s(String.length(field), _) == field : String}
  M.take_append_len(field, post)

def natural.end(+start: U32, +end: U32, +size: Nat, h: {U32.to_nat(end) == Nat.add(U32.to_nat(start), size) : Nat}) -> N.le(U32.to_nat(start), U32.to_nat(end)):
  %Equal.sym(Nat, U32.to_nat(end), Nat.add(U32.to_nat(start), size), h) : N.le(U32.to_nat(start), _)
  N.le_add_right(U32.to_nat(start), size)

def length(+start: U32, +end: U32, +size: Nat, +h: {U32.to_nat(end) == Nat.add(U32.to_nat(start), size) : Nat}) ->
  {U32.to_nat(U32.sub(end, start)) == size : Nat}:
  +a = U32.to_nat(start)
  +b = U32.to_nat(end)
  %Equal.sym(Nat, U32.to_nat(U32.sub(end, start)), Nat.sub(b, a), L.u32_sub_nat(end, start, natural.end(start, end, size, h))) : {_ == size : Nat}
  %Equal.sym(Nat, b, Nat.add(a, size), h) : {Nat.sub(_, a) == size : Nat}
  N.add_sub_cancel_left(a, size)

def inside(+start: U32, +end: U32, +len: U32, +hs: N.le(U32.to_nat(start), U32.to_nat(end)), +he: N.le(U32.to_nat(end), U32.to_nat(len))) ->
  +Sigma<N.le(U32.to_nat(start), U32.to_nat(len)), _ => N.le(U32.to_nat(U32.sub(end, start)), U32.to_nat(U32.sub(len, start)))>:
  +a = U32.to_nat(start)
  +b = U32.to_nat(end)
  +n = U32.to_nat(len)
  +ht = N.le_trans(a, b, n, hs, he)
  k : N.le(U32.to_nat(U32.sub(end, start)), U32.to_nat(U32.sub(len, start))) = (
    %Equal.sym(Nat, U32.to_nat(U32.sub(end, start)), Nat.sub(b, a), L.u32_sub_nat(end, start, hs)) : N.le(_, U32.to_nat(U32.sub(len, start)))
    %Equal.sym(Nat, U32.to_nat(U32.sub(len, start)), Nat.sub(n, a), L.u32_sub_nat(len, start, ht)) : N.le(Nat.sub(b, a), _)
    N.sub_le_sub_right(b, n, he, a))
  (ht, k)

def raw(+len: U32, +t: T.Tree<U32>, +start: U32, +end: U32, +pre: String, +field: String, +post: String,
  whole: {Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}) == pre ++ (field ++ post) : String},
  +si: {U32.to_nat(start) == String.length(pre) : Nat},
  ei: {U32.to_nat(end) == Nat.add(U32.to_nat(start), String.length(field)) : Nat}) ->
  {Span.Raw(len, t, start, U32.sub(end, start)) == field : String}:
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}), pre ++ (field ++ post), whole) :
    {String.take(String.drop(_, U32.to_nat(start)), U32.to_nat(U32.sub(end, start))) == field : String}
  %Equal.sym(Nat, U32.to_nat(U32.sub(end, start)), String.length(field), length(start, end, String.length(field), ei)) :
    {String.take(String.drop(pre ++ (field ++ post), U32.to_nat(start)), _) == field : String}
  %Equal.sym(Nat, U32.to_nat(start), String.length(pre), si) :
    {String.take(String.drop(pre ++ (field ++ post), _), String.length(field)) == field : String}
  text(pre, field, post)

def left.fit(+a: Nat, +b: Nat, +limit: Nat, h: N.lt(Nat.add(a, b), limit)) -> N.lt(a, limit):
  N.lt_of_le_of_lt(a, Nat.add(a, b), limit, N.le_add_right(a, b), h)

def prefix.fit(+pre: String, +s: String, +tail: String, +limit: Nat, h: N.lt(String.length(pre ++ (s ++ tail)), limit)) ->
  N.lt(Nat.add(String.length(pre), String.length(s)), limit):
  +p = String.length(pre)
  +n = String.length(s)
  +r = String.length(tail)
  +total : N.lt(Nat.add(Nat.add(p, n), r), limit) = (
    %N.add_assoc_sym(p, n, r) : N.lt(_, limit)
    %P.length_append(s, tail) : N.lt(Nat.add(p, _), limit)
    %P.length_append(pre, s ++ tail) : N.lt(_, limit)
    h)
  left.fit(Nat.add(p, n), r, limit, total)

def advance(+n: Nat, +i: U32, +limit: Nat, +fit: N.le(limit, L.pow2(32n)), h: N.lt(Nat.add(U32.to_nat(i), n), limit)) ->
  {U32.to_nat(P.advance(n, i)) == Nat.add(U32.to_nat(i), n) : Nat}:
  +i0 = U32.to_nat(i)
  %N.add_comm(n, i0) : {U32.to_nat(P.advance(n, i)) == _ : Nat}
  P.advance_nat(n, i, limit, fit, (%N.add_comm(i0, n) : N.lt(_, limit); h))
