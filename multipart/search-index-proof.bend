import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Prefix
import ../bytes/append-proof.bend as Packed

def Inside(+needle: String, +s: String, +start: Nat, r: Maybe<&2, Nat>) -> Type:
  match r:
    case None{}: Unit
    case Some{j}:
      N.le(start, j) & N.le(Nat.add(String.length(needle), j), String.length(s)) & {Search.window(needle, s, j) == True{} : Bool}

def extend(+needle: String, +s: String, +i: Nat, r: Maybe<&2, Nat>, h: Inside(needle, s, 1n+i, r)) -> Inside(needle, s, i, r):
  match r:
    case None{}: Unit{}
    case Some{+j}:
      (lo, (hi, yes)) = h
      (N.le_trans(i, 1n+i, j, N.le_of_lt(i, 1n+i, N.lt_succ_self(i)), lo), (hi, yes))

def found(+needle: String, +s: String, +i: Nat, +f: Nat, h: N.le(Nat.add(f, Nat.add(String.length(needle), i)), String.length(s)),
    e: {Search.window(needle, s, i) == True{} : Bool}) -> Inside(needle, s, i, Some{i}):
  +w = Nat.add(String.length(needle), i)
  (N.le_refl(i), (N.le_trans(w, Nat.add(f, w), String.length(s), Packed.le_add_left(w, f), h), e))

def first(f: Nat, hit: Bool, +needle: String, +s: String, +i: Nat,
    eq: {Search.window(needle, s, i) == hit : Bool}, h: N.le(Nat.add(f, Nat.add(String.length(needle), i)), String.length(s))) ->
    Inside(needle, s, i, Search.first(f, hit, needle, s, i)):
  match f hit:
    case 0n True{}: found(needle, s, i, 0n, h, eq)
    case 1n+q True{}: found(needle, s, i, 1n+q, h, eq)
    case 0n False{}: Unit{}
    case 1n+ +q False{}:
      +n = String.length(needle)
      +j : Nat = 1n+i
      +yes = Search.window(needle, s, j)
      +next : N.le(Nat.add(q, Nat.add(n, j)), String.length(s)) =
        (%Equal.sym(Nat, Nat.add(q, Nat.add(n, j)), 1n+Nat.add(q, Nat.add(n, i)), Search.advance_room(q, n, i)) : N.le(_, String.length(s)); h)
      extend(needle, s, i, Search.first(q, yes, needle, s, j), first(q, yes, needle, s, j, {==}, next))

def seek(+needle: String, +s: String, +i: Nat, +nfit: N.le(String.length(needle), String.length(s)),
    +ifit: N.le(i, Nat.sub(String.length(s), String.length(needle)))) -> Inside(needle, s, i, Search.seek(s, needle, i)):
  +n = String.length(s)
  +k = String.length(needle)
  +f = Nat.sub(Nat.sub(n, k), i)
  +hit = Search.window(needle, s, i)
  +bound : N.le(Nat.add(f, Nat.add(k, i)), n) =
    (%Equal.sym(Nat, Nat.add(f, Nat.add(k, i)), n, Search.range_len(n, k, i, nfit, ifit)) : N.le(_, n); N.le_refl(n))
  %Equal.sym(Maybe<&2, Nat>, Search.seek(s, needle, i), Search.first(f, hit, needle, s, i), Prefix.seek_range(s, needle, i, nfit, ifit)) :
    Inside(needle, s, i, _)
  first(f, hit, needle, s, i, {==}, bound)

def Lower(+start: Nat, hit: Maybe<&2, Nat>) -> Data:
  match hit:
    case None{}: Unit
    case Some{j}: N.le(start, j)

def earlier(+i: Nat, hit: Maybe<&2, Nat>, h: Lower(1n+i, hit)) -> Lower(i, hit):
  match hit:
    case None{}: Unit{}
    case Some{+j}: N.le_trans(i, 1n+i, j, N.le_of_lt(i, 1n+i, N.lt_succ_self(i)), h)

def lower_first(f: Nat, hit: Bool, +needle: String, +s: String, +i: Nat) -> Lower(i, Search.first(f, hit, needle, s, i)):
  match f hit:
    case 0n True{}: N.le_refl(i)
    case 1n+p True{}: N.le_refl(i)
    case 0n False{}: Unit{}
    case 1n+ +p False{}:
      +test = Search.window(needle, s, 1n+i)
      earlier(i, Search.first(p, test, needle, s, 1n+i), lower_first(p, test, needle, s, 1n+i))

def lower_range(short: Bool, past: Bool, +f: Nat, +needle: String, +s: String, +i: Nat) ->
    Lower(i, Search.first_range(short, past, f, needle, s, i)):
  match short past:
    case False{} False{}: lower_first(f, Search.window(needle, s, i), needle, s, i)
    case False{} True{}: Unit{}
    case True{} False{}: Unit{}
    case True{} True{}: Unit{}

def lower(+needle: String, +s: String, +i: Nat) -> Lower(i, Search.seek(s, needle, i)):
  +last = Nat.sub(String.length(s), String.length(needle))
  lower_range(Nat.is_lt(String.length(s), String.length(needle)), Nat.is_lt(last, i), Nat.sub(last, i), needle, s, i)
