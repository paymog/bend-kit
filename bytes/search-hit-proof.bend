import Base
import ./append-proof.bend as Packed
import ./search-proof.bend as Search
import ./search-prefix-proof.bend as Prefix
import ./search-resume-proof.bend as Resume
import bend-mathlib@0.8.0.0/nat.bend as MNat

def first_true(f: Nat, +needle: String, +s: String, +i: Nat) ->
    {Search.first(f, True{}, needle, s, i) == Some{i} : Maybe<&2, Nat>}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

def first_hit(f: Nat, hit: Bool, +more: Nat, +needle: String, +prefix: String, +tail: String, +i: Nat, +at: Nat,
    room: MNat.le(Nat.add(f, Nat.add(String.length(needle), i)), String.length(prefix)),
    found: {Search.first(f, hit, needle, prefix, i) == Some{at} : Maybe<&2, Nat>}) ->
    {Search.first(Nat.add(f, more), hit, needle, prefix ++ tail, i) == Some{at} : Maybe<&2, Nat>}:
  match f hit:
    case 0n True{}:
      Equal.trans(Maybe<&2, Nat>, Search.first(more, True{}, needle, prefix ++ tail, i), Some{i}, Some{at},
        first_true(more, needle, prefix ++ tail, i), found)
    case 1n+p True{}:
      found
    case 0n False{}:
      Empty.absurd({Search.first(more, False{}, needle, prefix ++ tail, i) == Some{at} : Maybe<&2, Nat>},
        Prefix.some_not_none(at, Equal.sym(Maybe<&2, Nat>, None{}, Some{at}, found)))
    case 1n+ +p False{}:
      +k = String.length(needle)
      +n = String.length(prefix)
      +j : Nat = 1n+i
      +s = prefix ++ tail
      +next_room : MNat.le(Nat.add(p, Nat.add(k, j)), n) = (
        %Equal.sym(Nat, Nat.add(p, Nat.add(k, j)), 1n+Nat.add(p, Nat.add(k, i)), Search.advance_room(p, k, i)) : MNat.le(_, n)
        room)
      +hw = MNat.le_trans(Nat.add(k, j), Nat.add(p, Nat.add(k, j)), n, Packed.le_add_left(Nat.add(k, j), p), next_room)
      %Equal.sym(Bool, Search.window(needle, s, j), Search.window(needle, prefix, j), Prefix.window_prefix(needle, prefix, tail, j, hw)) :
        {Search.first(Nat.add(p, more), _, needle, s, j) == Some{at} : Maybe<&2, Nat>}
      first_hit(p, Search.window(needle, prefix, j), more, needle, prefix, tail, j, at, next_room, found)

def seek_hit(+needle: String, +prefix: String, +tail: String, +at: Nat,
    +h: MNat.le(String.length(needle), String.length(prefix)),
    found: {Search.seek(prefix, needle, 0n) == Some{at} : Maybe<&2, Nat>}) ->
    {Search.seek(prefix ++ tail, needle, 0n) == Some{at} : Maybe<&2, Nat>}:
  +k = String.length(needle)
  +n = String.length(prefix)
  +s = prefix ++ tail
  +f = Nat.sub(n, k)
  +m = String.length(tail)
  +last = Nat.sub(String.length(s), k)
  +e : {last == Nat.add(f, m) : Nat} = (
    %Equal.sym(Nat, String.length(s), Nat.add(n, m), Packed.length_append(prefix, tail)) : {Nat.sub(_, k) == Nat.add(f, m) : Nat}
    Resume.appended_last(n, k, m, h))
  +h0 : MNat.le(Nat.add(k, 0n), n) = (%Equal.sym(Nat, Nat.add(k, 0n), k, MNat.add_zero(k)) : MNat.le(_, n); h)
  +old : {Search.first(f, Search.window(needle, prefix, 0n), needle, prefix, 0n) == Some{at} : Maybe<&2, Nat>} = (
    %Prefix.seek_zero(prefix, needle, h) : {_ == Some{at} : Maybe<&2, Nat>}
    found)
  +room : MNat.le(Nat.add(f, Nat.add(k, 0n)), n) = (
    %Equal.sym(Nat, Nat.add(k, 0n), k, MNat.add_zero(k)) : MNat.le(Nat.add(f, _), n)
    %Equal.sym(Nat, Nat.add(f, k), n, MNat.sub_add_cancel(n, k, h)) : MNat.le(_, n)
    MNat.le_refl(n))
  %Equal.sym(Maybe<&2, Nat>, Search.seek(s, needle, 0n), Search.first(last, Search.window(needle, s, 0n), needle, s, 0n),
      Prefix.seek_zero(s, needle, Resume.appended_room(prefix, tail, k, h))) : {_ == Some{at} : Maybe<&2, Nat>}
  %Equal.sym(Nat, last, Nat.add(f, m), e) : {Search.first(_, Search.window(needle, s, 0n), needle, s, 0n) == Some{at} : Maybe<&2, Nat>}
  %Equal.sym(Bool, Search.window(needle, s, 0n), Search.window(needle, prefix, 0n), Prefix.window_prefix(needle, prefix, tail, 0n, h0)) :
    {Search.first(Nat.add(f, m), _, needle, s, 0n) == Some{at} : Maybe<&2, Nat>}
  first_hit(f, Search.window(needle, prefix, 0n), m, needle, prefix, tail, 0n, at, room, old)

def index(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{i}:
      i

def hit_bound(f: Nat, hit: Bool, +needle: String, +s: String, +i: Nat, +at: Nat,
    found: {Search.first(f, hit, needle, s, i) == Some{at} : Maybe<&2, Nat>}) ->
    MNat.le(at, Nat.add(f, i)):
  match f hit:
    case 0n True{}:
      %found : MNat.le(index(_), i)
      MNat.le_refl(i)
    case 1n+ +p True{}:
      %found : MNat.le(index(_), 1n+Nat.add(p, i))
      Packed.le_add_left(i, 1n+p)
    case 0n False{}:
      Empty.absurd(MNat.le(at, i), Prefix.some_not_none(at, Equal.sym(Maybe<&2, Nat>, None{}, Some{at}, found)))
    case 1n+ +p False{}:
      %MNat.add_succ(p, i) : MNat.le(at, _)
      hit_bound(p, Search.window(needle, s, 1n+i), needle, s, 1n+i, at, found)

def short_none(past: Bool, +f: Nat, +needle: String, +s: String, +i: Nat) ->
    {Search.first_range(True{}, past, f, needle, s, i) == None{} : Maybe<&2, Nat>}:
  match past:
    case True{}:
      {==}
    case False{}:
      {==}

def hit_fits_if(short: Bool, +needle: String, +s: String, +at: Nat,
    e: {Nat.is_lt(String.length(s), String.length(needle)) == short : Bool},
    +found: {Search.seek(s, needle, 0n) == Some{at} : Maybe<&2, Nat>}) ->
    MNat.le(String.length(needle), String.length(s)):
  match short:
    case False{}:
      MNat.le_of_not_lt(String.length(s), String.length(needle), e)
    case True{}:
      +last = Nat.sub(String.length(s), String.length(needle))
      +past = Nat.is_lt(last, 0n)
      +f = Nat.sub(last, 0n)
      p : {None{} == Some{at} : Maybe<&2, Nat>} = (
        %short_none(past, f, needle, s, 0n) : {_ == Some{at} : Maybe<&2, Nat>}
        %e : {Search.first_range(_, past, f, needle, s, 0n) == Some{at} : Maybe<&2, Nat>}
        found)
      Empty.absurd(MNat.le(String.length(needle), String.length(s)), Prefix.some_not_none(at, Equal.sym(Maybe<&2, Nat>, None{}, Some{at}, p)))

def hit_fits(+needle: String, +s: String, +at: Nat, found: {Search.seek(s, needle, 0n) == Some{at} : Maybe<&2, Nat>}) ->
    MNat.le(String.length(needle), String.length(s)):
  hit_fits_if(Nat.is_lt(String.length(s), String.length(needle)), needle, s, at, {==}, found)

def seek_bound(+needle: String, +s: String, +at: Nat, +found: {Search.seek(s, needle, 0n) == Some{at} : Maybe<&2, Nat>}) ->
    MNat.le(Nat.add(at, String.length(needle)), String.length(s)):
  +k = String.length(needle)
  +n = String.length(s)
  +f = Nat.sub(n, k)
  +fit = hit_fits(needle, s, at, found)
  old : {Search.first(f, Search.window(needle, s, 0n), needle, s, 0n) == Some{at} : Maybe<&2, Nat>} = (
    %Prefix.seek_zero(s, needle, fit) : {_ == Some{at} : Maybe<&2, Nat>}
    found)
  +le : MNat.le(at, f) = (%MNat.add_zero(f) : MNat.le(at, _); hit_bound(f, Search.window(needle, s, 0n), needle, s, 0n, at, old))
  %MNat.sub_add_cancel(n, k, fit) : MNat.le(Nat.add(at, k), _)
  MNat.add_le_add_right(at, f, k, le)
