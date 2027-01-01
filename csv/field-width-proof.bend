import Base
import ./quote-chunks-proof.bend as Chunks
import ./roundtrip-model.bend as M
import ./wire-field-proof.bend as W
import ../bytes/append-proof.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def append.left(+a: String, +b: String) -> N.le(String.length(a), String.length(a ++ b)):
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), P.length_append(a, b)) : N.le(String.length(a), _)
  N.le_add_right(String.length(a), String.length(b))

def append.right(+a: String, +b: String) -> N.le(String.length(b), String.length(a ++ b)):
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), P.length_append(a, b)) : N.le(String.length(b), _)
  N.le_add_left(String.length(b), String.length(a))

def append.mono(+a: String, +b: String, +c: String, +d: String,
    x: N.le(String.length(a), String.length(c)), y: N.le(String.length(b), String.length(d))) -> N.le(String.length(a ++ b), String.length(c ++ d)):
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), P.length_append(a, b)) : N.le(_, String.length(c ++ d))
  %Equal.sym(Nat, String.length(c ++ d), Nat.add(String.length(c), String.length(d)), P.length_append(c, d)) : N.le(Nat.add(String.length(a), String.length(b)), _)
  N.add_le_add(String.length(a), String.length(b), String.length(c), String.length(d), x, y)

def rest.mono(+a: String, +b: String, +xs: List<&2, String>, +markers: N.le(String.length(a), String.length(b))) ->
    N.le(String.length(M.join.rest(a, xs, SNil{})), String.length(M.join.rest(b, xs, SNil{}))):
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      +u = M.join.rest(a, rest, SNil{})
      +v = M.join.rest(b, rest, SNil{})
      append.mono(a, x ++ u, b, x ++ v, markers,
        append.mono(x, u, x, v, N.le_refl(String.length(x)), rest.mono(a, b, rest, markers)))

def join.mono(+a: String, +b: String, +xs: List<&2, String>, +markers: N.le(String.length(a), String.length(b))) ->
    N.le(String.length(M.join(a, xs, SNil{})), String.length(M.join(b, xs, SNil{}))):
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      append.mono(x, M.join.rest(a, rest, SNil{}), x, M.join.rest(b, rest, SNil{}), N.le_refl(String.length(x)), rest.mono(a, b, rest, markers))

def decoded(+s: String) -> N.le(String.length(s), String.length(M.join("\"\"", M.chunks(s), SNil{}))):
  +x = M.chunks(s)
  %Equal.trans(String, M.join("\"", x, SNil{}), s ++ SNil{}, s, Chunks.reconstruct(s, SNil{}), P.append_nil(s)) : N.le(String.length(_), String.length(M.join("\"\"", x, SNil{})))
  join.mono("\"", "\"\"", x, {==})

def quoted.raw(+s: String) -> N.le(String.length(M.join("\"\"", M.chunks(s), SNil{})), String.length(W.text(True{}, s))):
  +raw = M.join("\"\"", M.chunks(s), SNil{})
  +inside = raw ++ "\""
  N.le_trans(String.length(raw), String.length(inside), 1n+String.length(inside), append.left(raw, "\""),
    N.le_of_lt(String.length(inside), 1n+String.length(inside), N.lt_succ_self(String.length(inside))))

def source(quoted: Bool, +s: String) -> N.le(String.length(s), String.length(W.text(quoted, s))):
  match quoted:
    case False{}: N.le_refl(String.length(s))
    case True{}: N.le_trans(String.length(s), String.length(M.join("\"\"", M.chunks(s), SNil{})), String.length(W.text(True{}, s)), decoded(s), quoted.raw(s))

def sub(+a: Nat, +b: Nat, +cap: Nat, h: N.le(a, b), room: N.lt(Nat.add(b, 3n), cap)) -> N.lt(Nat.add(a, 3n), cap):
  N.lt_of_le_of_lt(Nat.add(a, 3n), Nat.add(b, 3n), cap, N.add_le_add_right(a, b, 3n, h), room)
