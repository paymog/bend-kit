import Base
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def window(+p: Nat, +n: Nat, +s: String) -> String:
  M.take_s(n, Lane.drop_s(p, s))

def sub(+p: Nat, +n: Nat, +i: Nat, +m: Nat, +s: String, h: N.le(Nat.add(i, m), n)) ->
    {window(i, m, window(p, n, s)) == window(Nat.add(p, i), m, s) : String}:
  %Equal.sym(String, Lane.drop_s(Nat.add(p, i), s), Lane.drop_s(i, Lane.drop_s(p, s)), Pad.drop_add(p, i, s)) :
    {window(i, m, window(p, n, s)) == M.take_s(m, _) : String}
  Slice.window_prefix(i, m, n, Lane.drop_s(p, s), h)

def middle(+pre: String, +body: String, +tail: String) ->
    {window(String.length(pre), String.length(body), pre ++ (body ++ tail)) == body : String}:
  %Equal.sym(String, Lane.drop_s(String.length(pre), pre ++ (body ++ tail)), body ++ tail, M.drop_append_len(pre, body ++ tail)) :
    {M.take_s(String.length(body), _) == body : String}
  M.take_append_len(body, tail)

def sub_equal(+n: Nat, +p: Nat, +q: Nat, +i: Nat, +m: Nat, +a: String, +b: String, +h: N.le(Nat.add(i, m), n),
    eq: {window(p, n, a) == window(q, n, b) : String}) ->
    {window(Nat.add(p, i), m, a) == window(Nat.add(q, i), m, b) : String}:
  %sub(p, n, i, m, a, h) : {_ == window(Nat.add(q, i), m, b) : String}
  %sub(q, n, i, m, b, h) : {window(i, m, window(p, n, a)) == _ : String}
  Equal.cong(String, String, s => window(i, m, s), window(p, n, a), window(q, n, b), eq)

def word(+d: Nat, +t: Tree.Tree<U32>, +p: U32, sh: M.Shape3(d, t), hd: N.lt(d, 31n), hp: N.lt(U32.to_nat(p), L.pow2(d)),
    +s: String, eq: {window(Nat.mul(U32.to_nat(p), 4n), 4n, M.bytes_of(t)) == s : String}) ->
    {Lane.lanes(4n, Tree.read(U32, t, p)) == s : String}:
  %Equal.sym(String, Lane.lanes(4n, Tree.read(U32, t, p)), window(Nat.mul(U32.to_nat(p), 4n), 4n, M.bytes_of(t)), Ops.word_lanes(d, t, p, sh, hd, hp)) :
    {_ == s : String}
  eq

def word_equal(+da: Nat, +db: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +q: U32,
    sa: M.Shape3(da, a), sb: M.Shape3(db, b), ha: N.lt(da, 31n), hb: N.lt(db, 31n), pa: N.lt(U32.to_nat(p), L.pow2(da)), pb: N.lt(U32.to_nat(q), L.pow2(db)),
    eq: {window(Nat.mul(U32.to_nat(p), 4n), 4n, M.bytes_of(a)) == window(Nat.mul(U32.to_nat(q), 4n), 4n, M.bytes_of(b)) : String}) ->
    {Tree.read(U32, a, p) == Tree.read(U32, b, q) : U32}:
  +v = Tree.read(U32, a, p)
  +w = Tree.read(U32, b, q)
  +s = window(Nat.mul(U32.to_nat(q), 4n), 4n, M.bytes_of(b))
  Lane.ext(4n, v, w, Lane.full(v), Lane.full(w), Equal.trans(String, Lane.lanes(4n, v), s, Lane.lanes(4n, w), word(da, a, p, sa, ha, pa, s, eq),
    Equal.sym(String, Lane.lanes(4n, w), s, word(db, b, q, sb, hb, pb, s, {==}))))

def byte_head(s: String) -> {M.byte_at(s, 0n) == Lane.head_byte(M.take_s(1n, s)) : U32}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{_}, _}: {==}

def byte(+d: Nat, +t: Tree.Tree<U32>, +p: U32, sh: M.Shape3(d, t), hd: N.lt(d, 31n), hp: N.lt(U32.to_nat(p), Nat.mul(L.pow2(d), 4n))) ->
    {Packed.peek(t, p) == Lane.head_byte(window(U32.to_nat(p), 1n, M.bytes_of(t))) : U32}:
  +i = U32.to_nat(p)
  +b = M.bytes_of(t)
  %Equal.sym(U32, Packed.peek(t, p), M.byte_at(b, i), M.peek_bytes(d, t, p, Nat.is_lt(i, M.half_bytes(d)), {==}, sh, hd, hp)) :
    {_ == Lane.head_byte(window(i, 1n, b)) : U32}
  %Equal.sym(U32, M.byte_at(b, i), M.byte_at(Lane.drop_s(i, b), 0n), M.byte_at_drop(i, b)) :
    {_ == Lane.head_byte(window(i, 1n, b)) : U32}
  byte_head(Lane.drop_s(i, b))

def byte_equal(+da: Nat, +db: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +q: U32,
    sa: M.Shape3(da, a), sb: M.Shape3(db, b), ha: N.lt(da, 31n), hb: N.lt(db, 31n),
    pa: N.lt(U32.to_nat(p), Nat.mul(L.pow2(da), 4n)), pb: N.lt(U32.to_nat(q), Nat.mul(L.pow2(db), 4n)),
    eq: {window(U32.to_nat(p), 1n, M.bytes_of(a)) == window(U32.to_nat(q), 1n, M.bytes_of(b)) : String}) ->
    {Packed.peek(a, p) == Packed.peek(b, q) : U32}:
  %Equal.sym(U32, Packed.peek(a, p), Lane.head_byte(window(U32.to_nat(p), 1n, M.bytes_of(a))), byte(da, a, p, sa, ha, pa)) :
    {_ == Packed.peek(b, q) : U32}
  %Equal.sym(U32, Packed.peek(b, q), Lane.head_byte(window(U32.to_nat(q), 1n, M.bytes_of(b))), byte(db, b, q, sb, hb, pb)) :
    {Lane.head_byte(window(U32.to_nat(p), 1n, M.bytes_of(a))) == _ : U32}
  Equal.cong(String, U32, Lane.head_byte, window(U32.to_nat(p), 1n, M.bytes_of(a)), window(U32.to_nat(q), 1n, M.bytes_of(b)), eq)

def first(+p: Nat, +q: Nat, +n: Nat, +m: Nat, +a: String, +b: String, +h: N.le(m, n),
    eq: {window(p, n, a) == window(q, n, b) : String}) -> {window(p, m, a) == window(q, m, b) : String}:
  %Slice.take_take(m, n, Lane.drop_s(p, a), h) : {_ == window(q, m, b) : String}
  %Slice.take_take(m, n, Lane.drop_s(q, b), h) : {M.take_s(m, window(p, n, a)) == _ : String}
  Equal.cong(String, String, s => M.take_s(m, s), window(p, n, a), window(q, n, b), eq)

def left(+p: Nat, +n: Nat, +s: String, +tail: String, fit: N.le(Nat.add(p, n), String.length(s))) ->
    {window(p, n, s ++ tail) == window(p, n, s) : String}:
  %M.take_append_len(s, tail) : {window(p, n, s ++ tail) == window(p, n, _) : String}
  Equal.sym(String, window(p, n, M.take_s(String.length(s), s ++ tail)), window(p, n, s ++ tail),
    Slice.window_prefix(p, n, String.length(s), s ++ tail, fit))

def right(+p: Nat, +n: Nat, +s: String, +tail: String) ->
    {window(Nat.add(String.length(s), p), n, s ++ tail) == window(p, n, tail) : String}:
  %Equal.sym(String, Lane.drop_s(Nat.add(String.length(s), p), s ++ tail), Lane.drop_s(p, Lane.drop_s(String.length(s), s ++ tail)),
    Pad.drop_add(String.length(s), p, s ++ tail)) : {M.take_s(n, _) == window(p, n, tail) : String}
  %Equal.sym(String, Lane.drop_s(String.length(s), s ++ tail), tail, M.drop_append_len(s, tail)) :
    {window(p, n, _) == window(p, n, tail) : String}
  {==}

def frame_window(+s: String, +left_part: String, +body: String, +right_part: String, +p: Nat, +n: Nat,
    shape: {s == (left_part ++ body) ++ right_part : String},
    +pl: {String.length(left_part) == p : Nat}, +nl: {String.length(body) == n : Nat}) ->
    {window(p, n, s) == body : String}:
  %Equal.sym(String, s, (left_part ++ body) ++ right_part, shape) : {window(p, n, _) == body : String}
  %Equal.sym(String, (left_part ++ body) ++ right_part, left_part ++ (body ++ right_part), Packed.append_assoc(left_part, body, right_part)) :
    {window(p, n, _) == body : String}
  %pl : {window(_, n, left_part ++ (body ++ right_part)) == body : String}
  %nl : {window(String.length(left_part), _, left_part ++ (body ++ right_part)) == body : String}
  middle(left_part, body, right_part)
