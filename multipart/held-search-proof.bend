import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Prefix
import ../bytes/search-hit-proof.bend as Hit
import ../bytes/append-proof.bend as StringProof
import ../bytes/canonical-model.bend as Model
import ../bytes/slice-proof.bend as Slice
import ../bytes/copy-model.bend as Copy
import ./search-shift-proof.bend as Shift
import ./suffix-ready-proof.bend as Text

def first(f: Nat, yes: Bool, +d: String, +s: String, +i: Nat, +j: Nat,
    source: {Search.window(d, s, i) == yes : Bool}, h: {Search.first(f, yes, d, s, i) == Some{j} : Maybe<&2, Nat>}) ->
    {Search.window(d, s, j) == True{} : Bool}:
  match f yes:
    case 0n True{}: %h : {Search.window(d, s, Hit.index(_)) == True{} : Bool}; source
    case 1n+p True{}: %h : {Search.window(d, s, Hit.index(_)) == True{} : Bool}; source
    case 0n False{}:
      Empty.absurd({Search.window(d, s, j) == True{} : Bool}, Prefix.some_not_none(j, Equal.sym(Maybe<&2, Nat>, None{}, Some{j}, h)))
    case 1n+p False{}: first(p, Search.window(d, s, 1n+i), d, s, 1n+i, j, {==}, h)

def window(+d: String, +s: String, +i: Nat, +h: {Search.seek(s, d, 0n) == Some{i} : Maybe<&2, Nat>}) ->
    {Search.window(d, s, i) == True{} : Bool}:
  +fit = Hit.hit_fits(d, s, i, h)
  first(Nat.sub(String.length(s), String.length(d)), Search.window(d, s, 0n), d, s, 0n, i, {==},
    (%Prefix.seek_zero(s, d, fit) : {_ == Some{i} : Maybe<&2, Nat>}; h))
def front(+d: String, +prefix: String, +t: String, +i: Nat, fit: N.le(Nat.add(i, String.length(d)), String.length(prefix)),
    width: {String.length(prefix) == Nat.add(i, String.length(t)) : Nat},
    +at: {Search.window(d, t, 0n) == True{} : Bool}) -> {Search.seek(t, d, 0n) == Some{0n} : Maybe<&2, Nat>}:
  +l = String.length(d)
  +n = String.length(t)
  enough : N.le(l, n) = (
    %N.add_sub_cancel_left(i, n) : N.le(l, _)
    %width : N.le(l, Nat.sub(_, i))
    Copy.le_sub_of_add_le(i, l, String.length(prefix), fit))
  %Equal.sym(Maybe<&2, Nat>, Search.seek(t, d, 0n), Search.first(Nat.sub(n, l), Search.window(d, t, 0n), d, t, 0n), Prefix.seek_zero(t, d, enough)) :
    {_ == Some{0n} : Maybe<&2, Nat>}
  %Equal.sym(Bool, Search.window(d, t, 0n), True{}, at) : {Search.first(Nat.sub(n, l), _, d, t, 0n) == Some{0n} : Maybe<&2, Nat>}
  Hit.first_true(Nat.sub(n, l), d, t, 0n)

def dropped(+d: String, +s: String, +i: Nat, +h: {Search.seek(s, d, 0n) == Some{i} : Maybe<&2, Nat>}) ->
    {Search.seek(String.drop(s, i), d, 0n) == Some{0n} : Maybe<&2, Nat>}:
  +p = String.take(s, i)
  +t = String.drop(s, i)
  +r = String.length(p)
  +n = String.length(s)
  +k = String.length(d)
  +span = Hit.seek_bound(d, s, i, h)
  +ix = N.le_trans(i, Nat.add(i, k), n, N.le_add_right(i, k), span)
  +len : {r == i : Nat} = (
    %Equal.sym(String, p, Model.take_s(i, s), Slice.take_bridge(s, i)) : {String.length(_) == i : Nat}
    Model.length_take(i, s, ix))
  +join = Text.take_drop(s, i)
  pieces : {n == Nat.add(i, String.length(t)) : Nat} = (
    %join : {String.length(_) == Nat.add(i, String.length(t)) : Nat}
    %len : {String.length(p ++ t) == Nat.add(_, String.length(t)) : Nat}
    StringProof.length_append(p, t))
  yes : {Search.window(d, t, 0n) == True{} : Bool} = (
    %Shift.window(d, p, t, 0n) : {_ == True{} : Bool}
    %Equal.sym(Nat, Nat.add(r, 0n), r, N.add_zero(r)) : {Search.window(d, p ++ t, _) == True{} : Bool}
    %Equal.sym(Nat, r, i, len) : {Search.window(d, p ++ t, _) == True{} : Bool}
    %Equal.sym(String, p ++ t, s, join) : {Search.window(d, _, i) == True{} : Bool}
    window(d, s, i, h))
  front(d, s, t, i, span, pieces, yes)
