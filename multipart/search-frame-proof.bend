import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bytes/append-proof.bend as Packed
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Prefix
import ../bytes/search-hit-proof.bend as Hit
import ../bytes/search-resume-proof.bend as Resume
import ./search-shift-proof.bend as Shift

import ./header-text-proof.bend as Text
# Every position in the prefix is ruled out separately, including candidates
# that would overlap the suffix. The witness does not call the search loop.
def NoWindow(+needle: String, prefix: String, +suffix: String) -> Type:
  match prefix:
    case SNil{}: Unit
    case SCon{c, +t}:
      {Search.window(needle, SCon{c, t} ++ suffix, 0n) == False{} : Bool} & NoWindow(needle, t, suffix)

def zero(hit: Maybe<&2, Nat>) -> {hit == Shift.shifted(0n, hit) : Maybe<&2, Nat>}:
  match hit:
    case None{}: {==}
    case Some{i}: {==}

def add_one(+p: Nat, hit: Maybe<&2, Nat>) ->
    {Shift.shifted(1n, Shift.shifted(p, hit)) == Shift.shifted(1n+p, hit) : Maybe<&2, Nat>}:
  match hit:
    case None{}: {==}
    case Some{i}: {==}

def scan(+prefix: String, +suffix: String, +needle: String, +fuel: Nat, clear: NoWindow(needle, prefix, suffix)) ->
    {Search.first(Nat.add(String.length(prefix), fuel), Search.window(needle, prefix ++ suffix, 0n), needle, prefix ++ suffix, 0n) ==
      Shift.shifted(String.length(prefix), Search.first(fuel, Search.window(needle, suffix, 0n), needle, suffix, 0n)) : Maybe<&2, Nat>}:
  match prefix clear:
    case SNil{} Unit{}:
      zero(Search.first(fuel, Search.window(needle, suffix, 0n), needle, suffix, 0n))
    case SCon{+c, +t} Tuple{miss, remaining}:
      +r = t ++ suffix
      +s : String = SCon{c, r}
      +head : String = SCon{c, SNil{}}
      +p = String.length(t)
      +f = Nat.add(p, fuel)
      +result = Search.first(fuel, Search.window(needle, suffix, 0n), needle, suffix, 0n)
      +at = Search.window(needle, s, 1n)
      +later = Search.window(needle, r, 0n)
      step : {Search.first(f, at, needle, s, 1n) == Shift.shifted(1n, Search.first(f, later, needle, r, 0n)) : Maybe<&2, Nat>} = (
        %Shift.window(needle, head, r, 0n) : {Search.first(f, at, needle, s, 1n) == Shift.shifted(1n, Search.first(f, _, needle, r, 0n)) : Maybe<&2, Nat>}
        Shift.first(f, at, needle, head, r, 0n))
      %Equal.sym(Bool, Search.window(needle, s, 0n), False{}, miss) :
        {Search.first(1n+f, _, needle, s, 0n) == Shift.shifted(1n+p, result) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, Search.first(f, at, needle, s, 1n), Shift.shifted(1n, Search.first(f, later, needle, r, 0n)), step) :
        {_ == Shift.shifted(1n+p, result) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, Search.first(f, later, needle, r, 0n), Shift.shifted(p, result), scan(t, suffix, needle, fuel, remaining)) :
        {Shift.shifted(1n, _) == Shift.shifted(1n+p, result) : Maybe<&2, Nat>}
      add_one(p, result)

def first_match(+prefix: String, +suffix: String, +needle: String, +room: N.le(String.length(needle), String.length(suffix)),
    clear: NoWindow(needle, prefix, suffix), at: {Search.window(needle, suffix, 0n) == True{} : Bool}) ->
    {Search.seek(prefix ++ suffix, needle, 0n) == Some{String.length(prefix)} : Maybe<&2, Nat>}:
  +s = prefix ++ suffix
  +p = String.length(prefix)
  +n = String.length(suffix)
  +k = String.length(needle)
  +f = Nat.sub(n, k)
  +last = Nat.sub(String.length(s), k)
  +wide : N.le(k, String.length(s)) = (
    %Equal.sym(Nat, String.length(s), Nat.add(p, n), Packed.length_append(prefix, suffix)) : N.le(k, _)
    N.le_trans(k, n, Nat.add(p, n), room, Packed.le_add_left(n, p)))
  +fuel : {last == Nat.add(p, f) : Nat} = (
    %Equal.sym(Nat, String.length(s), Nat.add(p, n), Packed.length_append(prefix, suffix)) : {Nat.sub(_, k) == Nat.add(p, f) : Nat}
    %N.add_comm(n, p) : {Nat.sub(_, k) == Nat.add(p, f) : Nat}
    %N.add_comm(f, p) : {Nat.sub(Nat.add(n, p), k) == _ : Nat}
    Resume.appended_last(n, k, p, room))
  +hit = Search.window(needle, suffix, 0n)
  %Equal.sym(Maybe<&2, Nat>, Search.seek(s, needle, 0n), Search.first(last, Search.window(needle, s, 0n), needle, s, 0n), Prefix.seek_zero(s, needle, wide)) :
    {_ == Some{p} : Maybe<&2, Nat>}
  %Equal.sym(Nat, last, Nat.add(p, f), fuel) : {Search.first(_, Search.window(needle, s, 0n), needle, s, 0n) == Some{p} : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, Search.first(Nat.add(p, f), Search.window(needle, s, 0n), needle, s, 0n), Shift.shifted(p, Search.first(f, hit, needle, suffix, 0n)),
      scan(prefix, suffix, needle, f, clear)) : {_ == Some{p} : Maybe<&2, Nat>}
  %Equal.sym(Bool, hit, True{}, at) : {Shift.shifted(p, Search.first(f, _, needle, suffix, 0n)) == Some{p} : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, Search.first(f, True{}, needle, suffix, 0n), Some{0n}, Hit.first_true(f, needle, suffix, 0n)) :
    {Shift.shifted(p, _) == Some{p} : Maybe<&2, Nat>}
  %Equal.sym(Nat, Nat.add(p, 0n), p, N.add_zero(p)) : {Some{_} == Some{p} : Maybe<&2, Nat>}
  {==}

def absent_head(+prefix: String, +suffix: String, +head: U32, +tail: String, missing: Text.NoByte(prefix, head)) ->
    NoWindow(SCon{Chr{head}, tail}, prefix, suffix):
  match prefix missing:
    case SNil{} Unit{}: Unit{}
    case SCon{Chr{+c}, +r} Tuple{no, rest}:
      ((%Equal.sym(Bool, U32.is_eq(c, head), False{}, no) :
        {Bool.and(_, Search.window(tail, SCon{Chr{c}, r ++ suffix}, 1n)) == False{} : Bool}
      {==}), absent_head(r, suffix, head, tail, rest))

def clear_append(+prefix: String, +mid: String, +suffix: String, +needle: String,
    lhs: NoWindow(needle, prefix, mid ++ suffix), rhs: NoWindow(needle, mid, suffix)) -> NoWindow(needle, prefix ++ mid, suffix):
  match prefix lhs:
    case SNil{} Unit{}: rhs
    case SCon{+c, +t} Tuple{miss, rest}:
      ((%Equal.sym(String, (t ++ mid) ++ suffix, t ++ (mid ++ suffix), Packed.append_assoc(t, mid, suffix)) :
        {Search.window(needle, SCon{c, _}, 0n) == False{} : Bool}
      miss), clear_append(t, mid, suffix, needle, rest, rhs))

def starts(+needle: String, +more: String) -> {Search.window(needle, needle ++ more, 0n) == True{} : Bool}:
  match needle:
    case SNil{}: {==}
    case SCon{Chr{+c}, +tail}:
      +head : String = SCon{Chr{c}, SNil{}}
      +s = tail ++ more
      +same : {U32.is_eq(c, c) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_eq(c, c), Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), L.u32_is_eq_nat(c, c)) : {_ == True{} : Bool}; N.is_eq_refl(U32.to_nat(c)))
      %Equal.sym(Bool, U32.is_eq(c, c), True{}, same) :
        {Bool.and(_, Search.window(tail, head ++ s, 1n)) == True{} : Bool}
      %Equal.sym(Bool, Search.window(tail, head ++ s, 1n), Search.window(tail, s, 0n), Shift.window(tail, head, s, 0n)) :
        {_ == True{} : Bool}
      starts(tail, more)
