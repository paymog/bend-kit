import Base
import ./window-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bytes/copy-model.bend as C
import ../bytes/lane-proof.bend as Lane
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/slice-proof.bend as Slice
import bend-mathlib@0.8.0.0/nat.bend as N

def before(+s: String, +p: Nat, +text: String, +i: Nat, +n: Nat,
    +cap: N.le(p, String.length(s)), +fits: N.le(Nat.add(i, n), p)) ->
    {W.window(i, n, C.over(s, p, text)) == W.window(i, n, s) : String}:
  +pre = M.take_s(p, s)
  +rest = text ++ Lane.drop_s(Nat.add(p, String.length(text)), s)
  +bound : N.le(Nat.add(i, n), String.length(pre)) =
    (%Equal.sym(Nat, String.length(pre), p, M.length_take(p, s, cap)) : N.le(Nat.add(i, n), _); fits)
  Equal.trans(String, W.window(i, n, pre ++ rest), W.window(i, n, pre), W.window(i, n, s),
    W.left(i, n, pre, rest, bound), Slice.window_prefix(i, n, p, s, fits))

def after(+s: String, +p: Nat, +text: String, +i: Nat, +n: Nat,
    +cap: N.le(p, String.length(s)), +at: {i == Nat.add(p, String.length(text)) : Nat}) ->
    {W.window(i, n, C.over(s, p, text)) == W.window(i, n, s) : String}:
  +pre = M.take_s(p, s)
  +end = Nat.add(p, String.length(text))
  +rest = Lane.drop_s(end, s)
  +front = pre ++ text
  +all = C.over(s, p, text)
  +len : {String.length(front) == end : Nat} =
    Equal.trans(Nat, String.length(front), Nat.add(String.length(pre), String.length(text)), end, Packed.length_append(pre, text),
      Equal.cong(Nat, Nat, x => Nat.add(x, String.length(text)), String.length(pre), p, M.length_take(p, s, cap)))
  %Equal.sym(Nat, i, end, at) : {W.window(_, n, all) == W.window(_, n, s) : String}
  %Packed.append_assoc(pre, text, rest) : {W.window(end, n, _) == W.window(end, n, s) : String}
  %len : {W.window(_, n, front ++ rest) == W.window(end, n, s) : String}
  Equal.cong(String, String, x => M.take_s(n, x), Lane.drop_s(String.length(front), front ++ rest), rest, M.drop_append_len(front, rest))

def middle(+s: String, +p: Nat, +text: String, cap: N.le(p, String.length(s))) ->
    {W.window(p, String.length(text), C.over(s, p, text)) == text : String}:
  +pre = M.take_s(p, s)
  %M.length_take(p, s, cap) : {W.window(_, String.length(text), C.over(s, p, text)) == text : String}
  W.middle(pre, text, Lane.drop_s(Nat.add(p, String.length(text)), s))

def tail_at(+s: String, +p: Nat, +text: String, +n: Nat, +cap: N.le(p, String.length(s)), +fits: N.le(Nat.add(p, String.length(text)), n)) ->
    {Lane.drop_s(n, C.over(s, p, text)) == Lane.drop_s(n, s) : String}:
  +pre = M.take_s(p, s)
  +end = Nat.add(p, String.length(text))
  +rest = Lane.drop_s(end, s)
  +front = pre ++ text
  +k = Nat.sub(n, end)
  +len : {String.length(front) == end : Nat} =
    Equal.trans(Nat, String.length(front), Nat.add(String.length(pre), String.length(text)), end,
      Packed.length_append(pre, text), Equal.cong(Nat, Nat, x => Nat.add(x, String.length(text)), String.length(pre), p, M.length_take(p, s, cap)))
  %N.add_sub_of_le(end, n, fits) : {Lane.drop_s(_, C.over(s, p, text)) == Lane.drop_s(_, s) : String}
  %Packed.append_assoc(pre, text, rest) : {Lane.drop_s(Nat.add(end, k), _) == Lane.drop_s(Nat.add(end, k), s) : String}
  %len : {Lane.drop_s(Nat.add(_, k), front ++ rest) == Lane.drop_s(Nat.add(end, k), s) : String}
  %Equal.sym(String, Lane.drop_s(Nat.add(end, k), s), Lane.drop_s(k, rest), Pad.drop_add(end, k, s)) :
    {Lane.drop_s(Nat.add(String.length(front), k), front ++ rest) == _ : String}
  C.drop_len_add(front, k, rest)
