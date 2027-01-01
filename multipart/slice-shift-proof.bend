import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../bytes/from-pad-proof.bend as Pad

def take_nil(n: Nat) -> {Model.take_s(n, "") == "" : String}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def halves(p: Nat, +k: Nat, +s: String) ->
    {Model.take_s(Nat.add(p, k), s) == Model.take_s(p, s) ++ Model.take_s(k, Lane.drop_s(p, s)) : String}:
  match p s:
    case 0n _: {==}
    case 1n+r SNil{}: Equal.sym(String, Model.take_s(k, ""), "", take_nil(k))
    case 1n+r SCon{+c, +t}:
      Equal.cong(String, String, x => SCon{c, x}, Model.take_s(Nat.add(r, k), t), Model.take_s(r, t) ++ Model.take_s(k, Lane.drop_s(r, t)), halves(r, k, t))

def prefix(+p: Nat, +k: Nat, +s: String) ->
    {String.take(s, Nat.add(p, k)) == String.take(s, p) ++ String.take(String.drop(s, p), k) : String}:
  %Equal.sym(String, String.take(s, Nat.add(p, k)), Model.take_s(Nat.add(p, k), s), Slice.take_bridge(s, Nat.add(p, k))) :
    {_ == String.take(s, p) ++ String.take(String.drop(s, p), k) : String}
  %Equal.sym(String, String.take(s, p), Model.take_s(p, s), Slice.take_bridge(s, p)) :
    {Model.take_s(Nat.add(p, k), s) == _ ++ String.take(String.drop(s, p), k) : String}
  %Equal.sym(String, String.take(String.drop(s, p), k), Model.take_s(k, Lane.drop_s(p, s)), Slice.window_bridge(s, p, k)) :
    {Model.take_s(Nat.add(p, k), s) == Model.take_s(p, s) ++ _ : String}
  halves(p, k, s)

def tail(+p: Nat, +k: Nat, +s: String) -> {String.drop(s, Nat.add(p, k)) == String.drop(String.drop(s, p), k) : String}:
  %Equal.sym(String, String.drop(s, Nat.add(p, k)), Lane.drop_s(Nat.add(p, k), s), Slice.drop_bridge(s, Nat.add(p, k))) :
    {_ == String.drop(String.drop(s, p), k) : String}
  %Equal.sym(String, String.drop(s, p), Lane.drop_s(p, s), Slice.drop_bridge(s, p)) :
    {Lane.drop_s(Nat.add(p, k), s) == String.drop(_, k) : String}
  %Equal.sym(String, String.drop(Lane.drop_s(p, s), k), Lane.drop_s(k, Lane.drop_s(p, s)), Slice.drop_bridge(Lane.drop_s(p, s), k)) :
    {Lane.drop_s(Nat.add(p, k), s) == _ : String}
  Pad.drop_add(p, k, s)
