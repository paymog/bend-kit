import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as Q
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Prefix
import ../bytes/search-resume-proof.bend as Resume
import ../bytes/copy-model.bend as Copy
import ../bytes/search-hit-proof.bend as Hit
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice

def shifted(+p: Nat, hit: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit:
    case None{}: None{}
    case Some{i}: Some{Nat.add(p, i)}

def byte(+prefix: String, +tail: String, +i: Nat) ->
    {Model.byte_at(prefix ++ tail, Nat.add(String.length(prefix), i)) == Model.byte_at(tail, i) : U32}:
  match prefix:
    case SNil{}: {==}
    case SCon{Chr{c}, +r}: byte(r, tail, i)

def window(+needle: String, +prefix: String, +tail: String, +i: Nat) ->
    {Search.window(needle, prefix ++ tail, Nat.add(String.length(prefix), i)) == Search.window(needle, tail, i) : Bool}:
  match needle:
    case SNil{}: {==}
    case SCon{Chr{+c}, +r}:
      +p = String.length(prefix)
      %N.add_succ(p, i) :
        {Bool.and(U32.is_eq(Model.byte_at(prefix ++ tail, Nat.add(p, i)), c), Search.window(r, prefix ++ tail, _)) == Search.window(needle, tail, i) : Bool}
      %byte(prefix, tail, i) :
        {Bool.and(U32.is_eq(Model.byte_at(prefix ++ tail, Nat.add(p, i)), c), Search.window(r, prefix ++ tail, Nat.add(p, 1n+i))) == Bool.and(U32.is_eq(_, c), Search.window(r, tail, 1n+i)) : Bool}
      %window(r, prefix, tail, 1n+i) :
        {Bool.and(U32.is_eq(Model.byte_at(prefix ++ tail, Nat.add(p, i)), c), Search.window(r, prefix ++ tail, Nat.add(p, 1n+i))) == Bool.and(U32.is_eq(Model.byte_at(prefix ++ tail, Nat.add(p, i)), c), _) : Bool}
      {==}

def first(fuel: Nat, hit: Bool, +needle: String, +prefix: String, +tail: String, +i: Nat) ->
    {Search.first(fuel, hit, needle, prefix ++ tail, Nat.add(String.length(prefix), i)) ==
      shifted(String.length(prefix), Search.first(fuel, hit, needle, tail, i)) : Maybe<&2, Nat>}:
  match fuel hit:
    case 0n True{}: {==}
    case 1n+f True{}: {==}
    case 0n False{}: {==}
    case 1n+ +f False{}:
      +p = String.length(prefix)
      +s = prefix ++ tail
      +j : Nat = 1n+i
      %N.add_succ(p, i) :
        {Search.first(f, Search.window(needle, s, _), needle, s, _) == shifted(p, Search.first(f, Search.window(needle, tail, j), needle, tail, j)) : Maybe<&2, Nat>}
      %window(needle, prefix, tail, j) :
        {Search.first(f, Search.window(needle, s, Nat.add(p, j)), needle, s, Nat.add(p, j)) == shifted(p, Search.first(f, _, needle, tail, j)) : Maybe<&2, Nat>}
      first(f, Search.window(needle, s, Nat.add(p, j)), needle, prefix, tail, j)

def seek_fitting(+needle: String, +prefix: String, +tail: String,
    +fit: N.le(String.length(needle), String.length(tail))) ->
    {Search.seek(prefix ++ tail, needle, String.length(prefix)) ==
      shifted(String.length(prefix), Search.seek(tail, needle, 0n)) : Maybe<&2, Nat>}:
  +p = String.length(prefix)
  +t = String.length(tail)
  +k = String.length(needle)
  +s = prefix ++ tail
  +last = Nat.sub(String.length(s), k)
  +f = Nat.sub(t, k)
  +length : {last == Nat.add(f, p) : Nat} = (
    %Equal.sym(Nat, String.length(s), Nat.add(p, t), Packed.length_append(prefix, tail)) : {Nat.sub(_, k) == Nat.add(f, p) : Nat}
    %N.add_comm(t, p) : {Nat.sub(_, k) == Nat.add(f, p) : Nat}
    Resume.appended_last(t, k, p, fit))
  +room : N.le(p, last) =
    (%Equal.sym(Nat, last, Nat.add(f, p), length) : N.le(p, _); Packed.le_add_left(p, f))
  fuel : {Nat.sub(last, p) == f : Nat} =
    (%Equal.sym(Nat, last, Nat.add(f, p), length) : {Nat.sub(_, p) == f : Nat}; N.add_sub_cancel(f, p))
  +wide : N.le(k, String.length(s)) = (
    %Equal.sym(Nat, String.length(s), Nat.add(p, t), Packed.length_append(prefix, tail)) : N.le(k, _)
    N.le_trans(k, t, Nat.add(p, t), fit, Packed.le_add_left(t, p)))
  %Equal.sym(Maybe<&2, Nat>, Search.seek(s, needle, p), Search.first(Nat.sub(last, p), Search.window(needle, s, p), needle, s, p),
      Prefix.seek_range(s, needle, p, wide, room)) : {_ == shifted(p, Search.seek(tail, needle, 0n)) : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, Search.seek(tail, needle, 0n), Search.first(f, Search.window(needle, tail, 0n), needle, tail, 0n), Prefix.seek_zero(tail, needle, fit)) :
    {Search.first(Nat.sub(last, p), Search.window(needle, s, p), needle, s, p) == shifted(p, _) : Maybe<&2, Nat>}
  %Equal.sym(Nat, Nat.sub(last, p), f, fuel) :
    {Search.first(_, Search.window(needle, s, p), needle, s, p) == shifted(p, Search.first(f, Search.window(needle, tail, 0n), needle, tail, 0n)) : Maybe<&2, Nat>}
  %N.add_zero(p) :
    {Search.first(f, Search.window(needle, s, _), needle, s, _) == shifted(p, Search.first(f, Search.window(needle, tail, 0n), needle, tail, 0n)) : Maybe<&2, Nat>}
  %window(needle, prefix, tail, 0n) :
    {Search.first(f, Search.window(needle, s, Nat.add(p, 0n)), needle, s, Nat.add(p, 0n)) == shifted(p, Search.first(f, _, needle, tail, 0n)) : Maybe<&2, Nat>}
  first(f, Search.window(needle, s, Nat.add(p, 0n)), needle, prefix, tail, 0n)

def short_past(within: Bool, +k: Nat, +p: Nat, +t: Nat, +n: Nat,
    size: {n == Nat.add(p, t) : Nat}, fit: N.le(k, n), too_short: N.lt(t, k),
    test: {Nat.is_le(p, Nat.sub(n, k)) == within : Bool}) -> N.lt(Nat.sub(n, k), p):
  match within:
    case False{}: N.lt_of_not_le(p, Nat.sub(n, k), test)
    case True{}:
      +f = Nat.sub(Nat.sub(n, k), p)
      joined : N.le(Nat.add(p, k), n) = (
        %Equal.sym(Nat, Nat.add(p, k), Nat.add(k, p), N.add_comm(p, k)) : N.le(_, n)
        %Search.range_len(n, k, p, fit, test) : N.le(Nat.add(k, p), _)
        Packed.le_add_left(Nat.add(k, p), f))
      enough : N.le(k, t) = (
        %N.add_sub_cancel_left(p, t) : N.le(k, _)
        %size : N.le(k, Nat.sub(_, p))
        Copy.le_sub_of_add_le(p, k, n, joined))
      Empty.absurd(N.lt(Nat.sub(n, k), p), Q.false_ne_true()(
        Equal.trans(Bool, False{}, Nat.is_le(k, t), True{},
          Equal.sym(Bool, Nat.is_le(k, t), False{}, N.not_le_of_lt(t, k, too_short)), enough)))

def seek_short_at(short: Bool, +needle: String, +prefix: String, +tail: String,
    all_short: {Nat.is_lt(String.length(prefix ++ tail), String.length(needle)) == short : Bool},
    too_short: N.lt(String.length(tail), String.length(needle))) ->
    {Search.seek(prefix ++ tail, needle, String.length(prefix)) == None{} : Maybe<&2, Nat>}:
  match short:
    case True{}:
      +s = prefix ++ tail
      +p = String.length(prefix)
      +last = Nat.sub(String.length(s), String.length(needle))
      %Equal.sym(Bool, Nat.is_lt(String.length(s), String.length(needle)), True{}, all_short) :
        {Search.first_range(_, Nat.is_lt(last, p), Nat.sub(last, p), needle, s, p) == None{} : Maybe<&2, Nat>}
      Hit.short_none(Nat.is_lt(last, p), Nat.sub(last, p), needle, s, p)
    case False{}:
      +s = prefix ++ tail
      +p = String.length(prefix)
      +t = String.length(tail)
      +k = String.length(needle)
      +n = String.length(s)
      +last = Nat.sub(n, k)
      +fit = N.le_of_not_lt(n, k, all_short)
      past : N.lt(last, p) = short_past(Nat.is_le(p, last), k, p, t, n,
        Packed.length_append(prefix, tail), fit, too_short, {==})
      Prefix.seek_past(s, needle, p, past)

def seek_if(short: Bool, +needle: String, +prefix: String, +tail: String,
    +test: {Nat.is_lt(String.length(tail), String.length(needle)) == short : Bool}) ->
    {Search.seek(prefix ++ tail, needle, String.length(prefix)) ==
      shifted(String.length(prefix), Search.seek(tail, needle, 0n)) : Maybe<&2, Nat>}:
  match short:
    case False{}:
      seek_fitting(needle, prefix, tail, N.le_of_not_lt(String.length(tail), String.length(needle), test))
    case True{}:
      +k = String.length(needle)
      +t = String.length(tail)
      +s = prefix ++ tail
      +p = String.length(prefix)
      +f = Nat.sub(t, k)
      %Equal.sym(Bool, Nat.is_lt(t, k), True{}, test) :
        {Search.seek(s, needle, p) == shifted(p, Search.first_range(_, Nat.is_lt(f, 0n), Nat.sub(f, 0n), needle, tail, 0n)) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, Search.first_range(True{}, Nat.is_lt(f, 0n), Nat.sub(f, 0n), needle, tail, 0n), None{},
          Hit.short_none(Nat.is_lt(f, 0n), Nat.sub(f, 0n), needle, tail, 0n)) : {Search.seek(s, needle, p) == shifted(p, _) : Maybe<&2, Nat>}
      seek_short_at(Nat.is_lt(String.length(s), k), needle, prefix, tail, {==}, test)

def seek(+needle: String, +prefix: String, +tail: String) ->
    {Search.seek(prefix ++ tail, needle, String.length(prefix)) ==
      shifted(String.length(prefix), Search.seek(tail, needle, 0n)) : Maybe<&2, Nat>}:
  seek_if(Nat.is_lt(String.length(tail), String.length(needle)), needle, prefix, tail, {==})

def after_drop(+s: String, +more: String, +needle: String, +cut: Nat, fit: N.le(cut, String.length(s))) ->
    {Search.seek(s ++ more, needle, cut) == shifted(cut, Search.seek(String.drop(s, cut) ++ more, needle, 0n)) : Maybe<&2, Nat>}:
  +p = String.take(s, cut)
  +r = String.drop(s, cut)
  +h : {p ++ r == s : String} = (
    %Equal.sym(String, p, Model.take_s(cut, s), Slice.take_bridge(s, cut)) : {_ ++ r == s : String}
    %Equal.sym(String, r, Lane.drop_s(cut, s), Slice.drop_bridge(s, cut)) : {Model.take_s(cut, s) ++ _ == s : String}
    Model.take_drop(cut, s))
  +size : {String.length(p) == cut : Nat} = (
    %Equal.sym(String, p, Model.take_s(cut, s), Slice.take_bridge(s, cut)) : {String.length(_) == cut : Nat}
    Model.length_take(cut, s, fit))
  %h : {Search.seek(_ ++ more, needle, cut) == shifted(cut, Search.seek(r ++ more, needle, 0n)) : Maybe<&2, Nat>}
  %Equal.sym(String, (p ++ r) ++ more, p ++ (r ++ more), Packed.append_assoc(p, r, more)) :
    {Search.seek(_, needle, cut) == shifted(cut, Search.seek(r ++ more, needle, 0n)) : Maybe<&2, Nat>}
  %size : {Search.seek(p ++ (r ++ more), needle, _) == shifted(_, Search.seek(r ++ more, needle, 0n)) : Maybe<&2, Nat>}
  seek(needle, p, r ++ more)

def after_miss(+s: String, +more: String, +needle: String, +overlap: Nat, fit: N.le(Nat.sub(String.length(s), overlap), String.length(s)),
    width: {String.length(needle) == 1n+overlap : Nat}, missed: {Search.seek(s, needle, 0n) == None{} : Maybe<&2, Nat>}) ->
    {Search.seek(s ++ more, needle, 0n) ==
      shifted(Nat.sub(String.length(s), overlap), Search.seek(String.drop(s, Nat.sub(String.length(s), overlap)) ++ more, needle, 0n)) : Maybe<&2, Nat>}:
  +cut = Nat.sub(String.length(s), overlap)
  Equal.trans(Maybe<&2, Nat>, Search.seek(s ++ more, needle, 0n), Search.seek(s ++ more, needle, cut),
    shifted(cut, Search.seek(String.drop(s, cut) ++ more, needle, 0n)), Resume.resume(overlap, needle, s, more, width, missed),
    after_drop(s, more, needle, cut, fit))
