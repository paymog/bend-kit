import Base
import ./window-proof.bend as W
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N

def header(+archive: String, +prefix: String, +head: String, +data: String, +pad: String, +p: Nat, +h: Nat,
    +shape: {archive == ((prefix ++ head) ++ data) ++ pad : String}, +start: {String.length(prefix) == p : Nat}, +width: {String.length(head) == h : Nat}) ->
    {W.window(p, h, archive) == head : String}:
  W.frame_window(archive, prefix, head, data ++ pad, p, h,
    Equal.trans(String, archive, ((prefix ++ head) ++ data) ++ pad, (prefix ++ head) ++ (data ++ pad), shape, Packed.append_assoc(prefix ++ head, data, pad)), start, width)

def payload(+archive: String, +prefix: String, +head: String, +data: String, +pad: String, +p: Nat, +h: Nat, +n: Nat,
    shape: {archive == ((prefix ++ head) ++ data) ++ pad : String}, start: {String.length(prefix) == p : Nat}, width: {String.length(head) == h : Nat},
    size: {String.length(data) == n : Nat}) -> {W.window(Nat.add(p, h), n, archive) == data : String}:
  +front = prefix ++ head
  +len : {String.length(front) == Nat.add(p, h) : Nat} =
    (%start : {String.length(front) == Nat.add(_, h) : Nat};
     %width : {String.length(front) == Nat.add(String.length(prefix), _) : Nat};
     Packed.length_append(prefix, head))
  W.frame_window(archive, front, data, pad, Nat.add(p, h), n, shape, len, size)

def previous(+archive: String, +prefix: String, +head: String, +data: String, +pad: String, +i: Nat, +n: Nat,
    shape: {archive == ((prefix ++ head) ++ data) ++ pad : String}, fit: N.le(Nat.add(i, n), String.length(prefix))) ->
    {W.window(i, n, archive) == W.window(i, n, prefix) : String}:
  %Equal.sym(String, archive, ((prefix ++ head) ++ data) ++ pad, shape) : {W.window(i, n, _) == W.window(i, n, prefix) : String}
  %Equal.sym(String, ((prefix ++ head) ++ data) ++ pad, (prefix ++ head) ++ (data ++ pad), Packed.append_assoc(prefix ++ head, data, pad)) :
    {W.window(i, n, _) == W.window(i, n, prefix) : String}
  %Equal.sym(String, (prefix ++ head) ++ (data ++ pad), prefix ++ (head ++ (data ++ pad)), Packed.append_assoc(prefix, head, data ++ pad)) :
    {W.window(i, n, _) == W.window(i, n, prefix) : String}
  W.left(i, n, prefix, head ++ (data ++ pad), fit)
