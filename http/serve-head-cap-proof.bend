import Base
import ./pure.bend as Http
import ../bytes/search-proof.bend as Search
import ../bytes/search-hit-proof.bend as Hit
import ../bytes/search-prefix-proof.bend as Prefix
import ../bytes/search-resume-proof.bend as Resume
import bend-mathlib@0.8.0.0/nat.bend as MNat

def lower_first(fuel: Nat, found: Bool, +needle: String, +s: String, +i: Nat, +j: Nat,
    e: {Search.first(fuel, found, needle, s, i) == Some{j} : Maybe<&2, Nat>}) -> MNat.le(i, j):
  match fuel found:
    case 0n True{}:
      %e : MNat.le(i, Hit.index(_))
      MNat.le_refl(i)
    case 1n+k True{}:
      %e : MNat.le(i, Hit.index(_))
      MNat.le_refl(i)
    case 0n False{}:
      Empty.absurd(MNat.le(i, j), Prefix.some_not_none(j, Equal.sym(Maybe<&2, Nat>, None{}, Some{j}, e)))
    case 1n+k False{}:
      MNat.le_trans(i, 1n+i, j, MNat.le_add_left(i, 1n), lower_first(k, Search.window(needle, s, 1n+i), needle, s, 1n+i, j, e))

def lower_range(short: Bool, past: Bool, +fuel: Nat, +needle: String, +s: String, +i: Nat, +j: Nat,
    e: {Search.first_range(short, past, fuel, needle, s, i) == Some{j} : Maybe<&2, Nat>}) -> MNat.le(i, j):
  match short past:
    case False{} False{}:
      lower_first(fuel, Search.window(needle, s, i), needle, s, i, j, e)
    case False{} True{}:
      Empty.absurd(MNat.le(i, j), Prefix.some_not_none(j, Equal.sym(Maybe<&2, Nat>, None{}, Some{j}, e)))
    case True{} True{}:
      Empty.absurd(MNat.le(i, j), Prefix.some_not_none(j, Equal.sym(Maybe<&2, Nat>, None{}, Some{j}, e)))
    case True{} False{}:
      Empty.absurd(MNat.le(i, j), Prefix.some_not_none(j, Equal.sym(Maybe<&2, Nat>, None{}, Some{j}, e)))

def lower(+s: String, +needle: String, +i: Nat, +j: Nat, e: {Search.seek(s, needle, i) == Some{j} : Maybe<&2, Nat>}) -> MNat.le(i, j):
  +last = Nat.sub(String.length(s), String.length(needle))
  lower_range(Nat.is_lt(String.length(s), String.length(needle)), Nat.is_lt(last, i), Nat.sub(last, i), needle, s, i, j, e)

def room(+n: Nat) -> MNat.le(n, Nat.add(Nat.sub(n, 3n), 3n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n+k:
      %Equal.sym(Nat, Nat.sub(k, 0n), k, MNat.sub_zero(k)) : MNat.le(3n+k, Nat.add(_, 3n))
      %Equal.sym(Nat, Nat.add(k, 3n), Nat.add(3n, k), MNat.add_comm(k, 3n)) : MNat.le(3n+k, _)
      MNat.le_refl(3n+k)

def crossed(+n: Nat, +i: Nat, p: MNat.le(Nat.sub(n, 3n), i)) -> MNat.lt(n, Nat.add(i, 4n)):
  %MNat.add_succ_sym(i, 3n) : MNat.lt(n, _)
  MNat.lt_succ_of_le(n, Nat.add(i, 3n), MNat.le_trans(n, Nat.add(Nat.sub(n, 3n), 3n), Nat.add(i, 3n),
    room(n), MNat.add_le_add_right(Nat.sub(n, 3n), i, 3n, p)))

def after_miss(+prefix: String, +tail: String, +j: Nat, miss: {Search.seek(prefix, Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>},
    hit: {Search.seek(prefix ++ tail, Http.head.blank(), 0n) == Some{j} : Maybe<&2, Nat>}) ->
    MNat.lt(String.length(prefix), Nat.add(j, 4n)):
  +i = Nat.sub(String.length(prefix), 3n)
  +needle = Http.head.blank()
  +e = Resume.resume(3n, needle, prefix, tail, {==}, miss)
  crossed(String.length(prefix), j, lower(prefix ++ tail, needle, i, j, (%e : {_ == Some{j} : Maybe<&2, Nat>}; hit)))
