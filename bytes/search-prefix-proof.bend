# Extending the input cannot introduce a match at an already checked position.
import Base
import ./search-proof.bend as Search
import ./canonical-model.bend as Model
import ./append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as MNat

# A window that fits wholly in the prefix sees the same octets after append.
def window_prefix(+needle: String, +prefix: String, +tail: String, +i: Nat,
    +room: MNat.le(Nat.add(String.length(needle), i), String.length(prefix))) ->
    {Search.window(needle, prefix ++ tail, i) == Search.window(needle, prefix, i) : Bool}:
  match needle:
    case SNil{}:
      {==}
    case SCon{Chr{c}, +rest}:
      +n = String.length(rest)
      +len = String.length(prefix)
      +e0 : MNat.le(1n+i, 1n+Nat.add(n, i)) = Packed.le_add_left(i, n)
      +h1 = MNat.le_trans(1n+i, 1n+Nat.add(n, i), len, e0, room)
      +hi = MNat.lt_of_lt_of_le(i, 1n+i, len, MNat.lt_succ_self(i), h1)
      +step : MNat.le(Nat.add(n, 1n+i), len) = (%MNat.add_succ_sym(n, i) : MNat.le(_, len); room)
      %Equal.sym(U32, Model.byte_at(prefix ++ tail, i), Model.byte_at(prefix, i), Model.byte_at_left(prefix, tail, i, hi)) :
        {Bool.and(U32.is_eq(_, c), Search.window(rest, prefix ++ tail, 1n+i)) ==
          Bool.and(U32.is_eq(Model.byte_at(prefix, i), c), Search.window(rest, prefix, 1n+i)) : Bool}
      %Equal.sym(Bool, Search.window(rest, prefix ++ tail, 1n+i), Search.window(rest, prefix, 1n+i), window_prefix(rest, prefix, tail, 1n+i, step)) :
        {Bool.and(U32.is_eq(Model.byte_at(prefix, i), c), _) ==
          Bool.and(U32.is_eq(Model.byte_at(prefix, i), c), Search.window(rest, prefix, 1n+i)) : Bool}
      {==}

def absent(m: Maybe<&2, Nat>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{i}:
      Unit

def some_not_none(+i: Nat, e: {Some{i} == None{} : Maybe<&2, Nat>}) -> Empty:
  %e : absent(_)
  Unit{}

def skip(f: Nat, hit: Bool, +more: Nat, +needle: String, +prefix: String, +tail: String, +i: Nat,
    room: MNat.le(Nat.add(f, Nat.add(String.length(needle), i)), String.length(prefix)),
    none: {Search.first(f, hit, needle, prefix, i) == None{} : Maybe<&2, Nat>}) ->
    {Search.first(Nat.add(1n+f, more), hit, needle, prefix ++ tail, i) ==
      Search.first(more, Search.window(needle, prefix ++ tail, Nat.add(1n+f, i)), needle, prefix ++ tail, Nat.add(1n+f, i)) : Maybe<&2, Nat>}:
  match f hit:
    case 0n True{}:
      Empty.absurd({Some{i} == Search.first(more, Search.window(needle, prefix ++ tail, 1n+i), needle, prefix ++ tail, 1n+i) : Maybe<&2, Nat>}, some_not_none(i, none))
    case 1n+p True{}:
      Empty.absurd({Some{i} == Search.first(more, Search.window(needle, prefix ++ tail, 1n+Nat.add(1n+p, i)), needle, prefix ++ tail, 1n+Nat.add(1n+p, i)) : Maybe<&2, Nat>}, some_not_none(i, none))
    case 0n False{}:
      {==}
    case 1n+ +p False{}:
      +n = String.length(needle)
      +len = String.length(prefix)
      +s = prefix ++ tail
      +j : Nat = 1n+i
      +next_room : MNat.le(Nat.add(p, Nat.add(n, j)), len) = (
        %Equal.sym(Nat, Nat.add(p, Nat.add(n, j)), 1n+Nat.add(p, Nat.add(n, i)), Search.advance_room(p, n, i)) : MNat.le(_, len)
        room)
      +hw = MNat.le_trans(Nat.add(n, j), Nat.add(p, Nat.add(n, j)), len, Packed.le_add_left(Nat.add(n, j), p), next_room)
      %Equal.sym(Bool, Search.window(needle, s, j), Search.window(needle, prefix, j), window_prefix(needle, prefix, tail, j, hw)) :
        {Search.first(Nat.add(1n+p, more), _, needle, s, j) ==
          Search.first(more, Search.window(needle, s, Nat.add(1n+1n+p, i)), needle, s, Nat.add(1n+1n+p, i)) : Maybe<&2, Nat>}
      %MNat.add_succ(1n+p, i) :
        {Search.first(Nat.add(1n+p, more), Search.window(needle, prefix, j), needle, s, j) ==
          Search.first(more, Search.window(needle, s, _), needle, s, _) : Maybe<&2, Nat>}
      skip(p, Search.window(needle, prefix, j), more, needle, prefix, tail, j, next_room, none)

def past_range(b: Bool, +f: Nat, +needle: String, +s: String, +i: Nat) ->
    {Search.first_range(b, True{}, f, needle, s, i) == None{} : Maybe<&2, Nat>}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def seek_past(+s: String, +needle: String, +i: Nat, h: MNat.lt(Nat.sub(String.length(s), String.length(needle)), i)) ->
    {Search.seek(s, needle, i) == None{} : Maybe<&2, Nat>}:
  +last = Nat.sub(String.length(s), String.length(needle))
  %Equal.sym(Bool, Nat.is_lt(last, i), True{}, h) :
    {Search.first_range(Nat.is_lt(String.length(s), String.length(needle)), _, Nat.sub(last, i), needle, s, i) == None{} : Maybe<&2, Nat>}
  past_range(Nat.is_lt(String.length(s), String.length(needle)), Nat.sub(last, i), needle, s, i)

def seek_range(+s: String, +needle: String, +i: Nat, h: MNat.le(String.length(needle), String.length(s)),
    hi: MNat.le(i, Nat.sub(String.length(s), String.length(needle)))) ->
    {Search.seek(s, needle, i) ==
      Search.first(Nat.sub(Nat.sub(String.length(s), String.length(needle)), i), Search.window(needle, s, i), needle, s, i) : Maybe<&2, Nat>}:
  +n = String.length(s)
  +k = String.length(needle)
  +j = Nat.sub(n, k)
  +f = Nat.sub(j, i)
  %Equal.sym(Bool, Nat.is_lt(n, k), False{}, MNat.not_lt_of_le(k, n, h)) :
    {Search.first_range(_, Nat.is_lt(j, i), f, needle, s, i) == Search.first(f, Search.window(needle, s, i), needle, s, i) : Maybe<&2, Nat>}
  %Equal.sym(Bool, Nat.is_lt(j, i), False{}, MNat.not_lt_of_le(i, j, hi)) :
    {Search.first_range(False{}, _, f, needle, s, i) == Search.first(f, Search.window(needle, s, i), needle, s, i) : Maybe<&2, Nat>}
  {==}

def seek_zero(+s: String, +needle: String, h: MNat.le(String.length(needle), String.length(s))) ->
    {Search.seek(s, needle, 0n) == Search.first(Nat.sub(String.length(s), String.length(needle)), Search.window(needle, s, 0n), needle, s, 0n) : Maybe<&2, Nat>}:
  +j = Nat.sub(String.length(s), String.length(needle))
  %MNat.sub_zero(j) :
    {Search.seek(s, needle, 0n) == Search.first(_, Search.window(needle, s, 0n), needle, s, 0n) : Maybe<&2, Nat>}
  seek_range(s, needle, 0n, h, MNat.zero_le(j))

def after_prefix(+n: Nat, +k: Nat, h: MNat.le(1n+k, n)) ->
    {Nat.sub(n, k) == 1n+Nat.sub(n, 1n+k) : Nat}:
  +r = Nat.sub(n, 1n+k)
  +e = MNat.sub_add_cancel(n, 1n+k, h)
  %e : {Nat.sub(_, k) == 1n+r : Nat}
  %Equal.sym(Nat, Nat.add(r, 1n+k), 1n+Nat.add(r, k), MNat.add_succ(r, k)) : {Nat.sub(_, k) == 1n+r : Nat}
  MNat.add_sub_cancel(1n+r, k)
