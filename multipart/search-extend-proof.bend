import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Prefix

def present(m: Maybe<&2, Nat>) -> Type:
  match m:
    case None{}: Empty
    case Some{i}: Unit

def none_hit(+j: Nat, e: {None{} == Some{j} : Maybe<&2, Nat>}) -> Empty:
  %Equal.sym(Maybe<&2, Nat>, None{}, Some{j}, e) : present(_)
  Unit{}

def immediate(f: Nat, +needle: String, +s: String, +i: Nat) -> {Search.first(f, True{}, needle, s, i) == Some{i} : Maybe<&2, Nat>}:
  match f:
    case 0n: {==}
    case 1n+p: {==}

def hit(f: Nat, yes: Bool, +more: Nat, +needle: String, +prefix: String, +tail: String, +i: Nat, +j: Nat,
    room: N.le(Nat.add(f, Nat.add(String.length(needle), i)), String.length(prefix)),
    found: {Search.first(f, yes, needle, prefix, i) == Some{j} : Maybe<&2, Nat>}) ->
    {Search.first(Nat.add(f, more), yes, needle, prefix ++ tail, i) == Some{j} : Maybe<&2, Nat>}:
  match f yes:
    case 0n True{}:
      Equal.trans(Maybe<&2, Nat>, Search.first(more, True{}, needle, prefix ++ tail, i), Some{i}, Some{j}, immediate(more, needle, prefix ++ tail, i), found)
    case 1n+p True{}: found
    case 0n False{}:
      Empty.absurd({Search.first(more, False{}, needle, prefix ++ tail, i) == Some{j} : Maybe<&2, Nat>}, none_hit(j, found))
    case 1n+ +p False{}:
      +n = String.length(needle)
      +k = String.length(prefix)
      +s = prefix ++ tail
      +next : Nat = 1n+i
      +remaining : N.le(Nat.add(p, Nat.add(n, next)), k) =
        (%Equal.sym(Nat, Nat.add(p, Nat.add(n, next)), 1n+Nat.add(p, Nat.add(n, i)), Search.advance_room(p, n, i)) : N.le(_, k); room)
      +window = N.le_trans(Nat.add(n, next), Nat.add(p, Nat.add(n, next)), k, Packed.le_add_left(Nat.add(n, next), p), remaining)
      %Equal.sym(Bool, Search.window(needle, s, next), Search.window(needle, prefix, next), Prefix.window_prefix(needle, prefix, tail, next, window)) :
        {Search.first(Nat.add(p, more), _, needle, s, next) == Some{j} : Maybe<&2, Nat>}
      hit(p, Search.window(needle, prefix, next), more, needle, prefix, tail, next, j, remaining, found)

def extend_fuel(+n: Nat, +k: Nat, +m: Nat, +fits: N.le(k, n)) ->
    {Nat.sub(Nat.add(n, m), k) == Nat.add(Nat.sub(n, k), m) : Nat}:
  +f = Nat.sub(n, k)
  %N.add_sub_of_le(k, n, fits) : {Nat.sub(Nat.add(_, m), k) == Nat.add(f, m) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(k, f), m), Nat.add(k, Nat.add(f, m)), N.add_assoc(k, f, m)) : {Nat.sub(_, k) == Nat.add(f, m) : Nat}
  %Equal.sym(Nat, Nat.add(k, Nat.add(f, m)), Nat.add(Nat.add(f, m), k), N.add_comm(k, Nat.add(f, m))) : {Nat.sub(_, k) == Nat.add(f, m) : Nat}
  N.add_sub_cancel(Nat.add(f, m), k)

def extend(+needle: String, +s: String, +tail: String, +j: Nat, +fits: N.le(String.length(needle), String.length(s)),
    found: {Search.seek(s, needle, 0n) == Some{j} : Maybe<&2, Nat>}) ->
    {Search.seek(s ++ tail, needle, 0n) == Some{j} : Maybe<&2, Nat>}:
  +n = String.length(s)
  +k = String.length(needle)
  +t = String.length(tail)
  +f = Nat.sub(n, k)
  +tail_len = Packed.length_append(s, tail)
  +fits_both : N.le(k, String.length(s ++ tail)) =
    (%Equal.sym(Nat, String.length(s ++ tail), Nat.add(n, t), tail_len) : N.le(k, _);
      N.le_trans(k, n, Nat.add(n, t), fits, N.le_add_right(n, t)))
  +room : N.le(Nat.add(f, Nat.add(k, 0n)), n) =
    (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.le(Nat.add(f, _), n)
     %Equal.sym(Nat, Nat.add(f, k), Nat.add(k, f), N.add_comm(f, k)) : N.le(_, n)
     %Equal.sym(Nat, Nat.add(k, f), n, N.add_sub_of_le(k, n, fits)) : N.le(_, n)
     N.le_refl(n))
  +window : N.le(Nat.add(k, 0n), n) = (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.le(_, n); fits)
  %Equal.sym(Maybe<&2, Nat>, Search.seek(s ++ tail, needle, 0n), Search.first(Nat.sub(String.length(s ++ tail), k), Search.window(needle, s ++ tail, 0n), needle, s ++ tail, 0n),
    Prefix.seek_zero(s ++ tail, needle, fits_both)) : {_ == Some{j} : Maybe<&2, Nat>}
  %Equal.sym(Nat, String.length(s ++ tail), Nat.add(n, t), tail_len) :
    {Search.first(Nat.sub(_, k), Search.window(needle, s ++ tail, 0n), needle, s ++ tail, 0n) == Some{j} : Maybe<&2, Nat>}
  %Equal.sym(Nat, Nat.sub(Nat.add(n, t), k), Nat.add(f, t), extend_fuel(n, k, t, fits)) :
    {Search.first(_, Search.window(needle, s ++ tail, 0n), needle, s ++ tail, 0n) == Some{j} : Maybe<&2, Nat>}
  %Equal.sym(Bool, Search.window(needle, s ++ tail, 0n), Search.window(needle, s, 0n), Prefix.window_prefix(needle, s, tail, 0n, window)) :
    {Search.first(Nat.add(f, t), _, needle, s ++ tail, 0n) == Some{j} : Maybe<&2, Nat>}
  hit(f, Search.window(needle, s, 0n), t, needle, s, tail, 0n, j, room,
    (%Prefix.seek_zero(s, needle, fits) : {_ == Some{j} : Maybe<&2, Nat>}; found))
