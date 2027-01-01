import Base
import ./overwrite-window-proof.bend as O
import ./window-proof.bend as W
import ../bytes/canonical-model.bend as M
import ../bytes/copy-model.bend as C
import bend-mathlib@0.8.0.0/nat.bend as N

def prefix(+s: String, +r: String, +p: Nat, +path: String, +n: Nat, +cap: N.le(p, String.length(s)), +fits: N.le(Nat.add(0n, n), p),
    layout: {r == C.over(s, p, path) : String}) -> {W.window(0n, n, r) == W.window(0n, n, s) : String}:
  %Equal.sym(String, r, C.over(s, p, path), layout) : {W.window(0n, n, _) == W.window(0n, n, s) : String}
  O.before(s, p, path, 0n, n, cap, fits)

def path(+s: String, +r: String, +p: Nat, +name: String, +n: Nat, +cap: N.le(p, String.length(s)),
    size: {String.length(name) == n : Nat}, layout: {r == C.over(s, p, name) : String}) -> {W.window(p, n, r) == name : String}:
  %Equal.sym(String, r, C.over(s, p, name), layout) : {W.window(p, n, _) == name : String}
  %size : {W.window(p, _, C.over(s, p, name)) == name : String}
  O.middle(s, p, name, cap)

def after_path(+s: String, +r: String, +p: Nat, +name: String, +e: Nat, +n: Nat, +cap: N.le(p, String.length(s)),
    end: {e == Nat.add(p, String.length(name)) : Nat}, layout: {r == C.over(s, p, name) : String}) ->
    {W.window(e, n, r) == W.window(e, n, s) : String}:
  %Equal.sym(String, r, C.over(s, p, name), layout) : {W.window(e, n, _) == W.window(e, n, s) : String}
  O.after(s, p, name, e, n, cap, end)
