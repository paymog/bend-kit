import Base
import ./archive-frame-prefix-proof.bend as Prefix
import ./window-proof.bend as W
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N

def extends(+src: String, +dst: String, +a: Nat, +b: Nat, +la: {String.length(src) == a : Nat}, +lb: {String.length(dst) == b : Nat},
    pre: Prefix.Prefix(src, dst)) -> N.le(a, b):
  (+rest, +old, _) = pre
  %la : N.le(_, b)
  %lb : N.le(String.length(src), _)
  %Equal.sym(String, dst, src ++ rest, old) : N.le(String.length(src), String.length(_))
  %Equal.sym(Nat, String.length(src ++ rest), Nat.add(String.length(src), String.length(rest)), Packed.length_append(src, rest)) : N.le(String.length(src), _)
  N.le_add_right(String.length(src), String.length(rest))

def keep(+src: String, +dst: String, +want: String, +p: Nat, +n: Nat, +cap: Nat,
    +len: {String.length(src) == cap : Nat}, +fits: N.le(Nat.add(p, n), cap),
    own: {W.window(p, n, src) == want : String}, pre: Prefix.Prefix(src, dst)) -> {W.window(p, n, dst) == want : String}:
  +view = Prefix.window(src, dst, p, n, pre, (%Equal.sym(Nat, String.length(src), cap, len) : N.le(Nat.add(p, n), _); fits))
  %Equal.sym(String, W.window(p, n, dst), W.window(p, n, src), view) : {_ == want : String}
  own
