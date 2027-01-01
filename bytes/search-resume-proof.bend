import Base
import ./append-proof.bend as Packed
import ./search-proof.bend as Search
import ./search-prefix-proof.bend as Prefix
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Once a prefix is exhausted, a match can start only in the overlap or later.
def appended_last(+p: Nat, +k: Nat, +t: Nat, h: MNat.le(k, p)) ->
    {Nat.sub(Nat.add(p, t), k) == Nat.add(Nat.sub(p, k), t) : Nat}:
  +f = Nat.sub(p, k)
  %MNat.sub_add_cancel(p, k, h) : {Nat.sub(Nat.add(_, t), k) == Nat.add(f, t) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(f, k), t), Nat.add(f, Nat.add(k, t)), MNat.add_assoc(f, k, t)) :
    {Nat.sub(_, k) == Nat.add(f, t) : Nat}
  %MNat.add_comm(t, k) : {Nat.sub(Nat.add(f, _), k) == Nat.add(f, t) : Nat}
  %MNat.add_assoc(f, t, k) :
    {Nat.sub(_, k) == Nat.add(f, t) : Nat}
  MNat.add_sub_cancel(Nat.add(f, t), k)

def appended_room(+prefix: String, +tail: String, +k: Nat, h: MNat.le(k, String.length(prefix))) ->
    MNat.le(k, String.length(prefix ++ tail)):
  %Equal.sym(Nat, String.length(prefix ++ tail), Nat.add(String.length(prefix), String.length(tail)), Packed.length_append(prefix, tail)) : MNat.le(k, _)
  MNat.le_trans(k, String.length(prefix), Nat.add(String.length(prefix), String.length(tail)), h,
    MNat.le_add_right(String.length(prefix), String.length(tail)))

def appended_seek(+needle: String, +prefix: String, +tail: String, +more: Nat,
    length: {String.length(tail) == 1n+more : Nat},
    +h: MNat.le(String.length(needle), String.length(prefix)),
    +none: {Search.seek(prefix, needle, 0n) == None{} : Maybe<&2, Nat>}) ->
    {Search.seek(prefix ++ tail, needle, 0n) == Search.seek(prefix ++ tail, needle, 1n+Nat.sub(String.length(prefix), String.length(needle))) : Maybe<&2, Nat>}:
  +p = String.length(prefix)
  +k = String.length(needle)
  +f = Nat.sub(p, k)
  +s = prefix ++ tail
  +last = Nat.sub(String.length(s), k)
  +j : Nat = 1n+f
  +count = Nat.add(j, more)
  +ok = appended_room(prefix, tail, k, h)
  +elast : {last == count : Nat} = (
    %Equal.sym(Nat, String.length(s), Nat.add(p, String.length(tail)), Packed.length_append(prefix, tail)) : {Nat.sub(_, k) == count : Nat}
    %Equal.sym(Nat, String.length(tail), 1n+more, length) : {Nat.sub(Nat.add(p, _), k) == count : Nat}
    %Equal.sym(Nat, Nat.sub(Nat.add(p, 1n+more), k), Nat.add(f, 1n+more), appended_last(p, k, 1n+more, h)) : {_ == count : Nat}
    MNat.add_succ(f, more))
  +hj : MNat.le(j, last) = (%Equal.sym(Nat, last, count, elast) : MNat.le(j, _); MNat.le_add_right(j, more))
  +fuel : {Nat.sub(last, j) == more : Nat} = (
    %Equal.sym(Nat, last, count, elast) : {Nat.sub(_, j) == more : Nat}
    MNat.add_sub_cancel_left(j, more))
  +old : {Search.first(f, Search.window(needle, prefix, 0n), needle, prefix, 0n) == None{} : Maybe<&2, Nat>} = (
    %Prefix.seek_zero(prefix, needle, h) : {_ == None{} : Maybe<&2, Nat>}
    none)
  +room : MNat.le(Nat.add(f, Nat.add(k, 0n)), p) = (
    %Equal.sym(Nat, Nat.add(k, 0n), k, MNat.add_zero(k)) : MNat.le(Nat.add(f, _), p)
    %Equal.sym(Nat, Nat.add(f, k), p, MNat.sub_add_cancel(p, k, h)) : MNat.le(_, p)
    MNat.le_refl(p))
  %Equal.sym(Maybe<&2, Nat>, Search.seek(s, needle, 0n), Search.first(last, Search.window(needle, s, 0n), needle, s, 0n), Prefix.seek_zero(s, needle, ok)) :
    {_ == Search.seek(s, needle, j) : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, Search.seek(s, needle, j), Search.first(Nat.sub(last, j), Search.window(needle, s, j), needle, s, j), Prefix.seek_range(s, needle, j, ok, hj)) :
    {Search.first(last, Search.window(needle, s, 0n), needle, s, 0n) == _ : Maybe<&2, Nat>}
  %Equal.sym(Nat, last, count, elast) :
    {Search.first(_, Search.window(needle, s, 0n), needle, s, 0n) == Search.first(Nat.sub(last, j), Search.window(needle, s, j), needle, s, j) : Maybe<&2, Nat>}
  %Equal.sym(Nat, Nat.sub(last, j), more, fuel) :
    {Search.first(count, Search.window(needle, s, 0n), needle, s, 0n) == Search.first(_, Search.window(needle, s, j), needle, s, j) : Maybe<&2, Nat>}
  %MNat.add_zero(j) :
    {Search.first(count, Search.window(needle, s, 0n), needle, s, 0n) == Search.first(more, Search.window(needle, s, _), needle, s, _) : Maybe<&2, Nat>}
  %Equal.sym(Bool, Search.window(needle, s, 0n), Search.window(needle, prefix, 0n),
      Prefix.window_prefix(needle, prefix, tail, 0n, (%Equal.sym(Nat, Nat.add(k, 0n), k, MNat.add_zero(k)) : MNat.le(_, p); h))) :
    {Search.first(count, _, needle, s, 0n) == Search.first(more, Search.window(needle, s, Nat.add(j, 0n)), needle, s, Nat.add(j, 0n)) : Maybe<&2, Nat>}
  Prefix.skip(f, Search.window(needle, prefix, 0n), more, needle, prefix, tail, 0n, room, old)

def append_nil(+s: String) -> {s ++ "" == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Equal.cong(String, String, x => SCon{h, x}, t ++ "", t, append_nil(t))

def exhausted(+tail: String, +needle: String, +prefix: String,
    +h: MNat.le(String.length(needle), String.length(prefix)),
    +none: {Search.seek(prefix, needle, 0n) == None{} : Maybe<&2, Nat>}) ->
    {Search.seek(prefix ++ tail, needle, 0n) == Search.seek(prefix ++ tail, needle, 1n+Nat.sub(String.length(prefix), String.length(needle))) : Maybe<&2, Nat>}:
  match tail:
    case SNil{}:
      +f = Nat.sub(String.length(prefix), String.length(needle))
      %Equal.sym(String, prefix ++ "", prefix, append_nil(prefix)) :
        {Search.seek(_, needle, 0n) == Search.seek(_, needle, 1n+f) : Maybe<&2, Nat>}
      Equal.trans(Maybe<&2, Nat>, Search.seek(prefix, needle, 0n), None{}, Search.seek(prefix, needle, 1n+f), none,
        Equal.sym(Maybe<&2, Nat>, Search.seek(prefix, needle, 1n+f), None{}, Prefix.seek_past(prefix, needle, 1n+f, MNat.lt_succ_self(f))))
    case SCon{+c, +t}:
      appended_seek(needle, prefix, SCon{c, t}, String.length(t), {==}, h, none)

def resume_if(short: Bool, +overlap: Nat, +needle: String, +prefix: String, +tail: String,
    +width: {String.length(needle) == 1n+overlap : Nat}, e: {Nat.is_lt(String.length(prefix), String.length(needle)) == short : Bool},
    +none: {Search.seek(prefix, needle, 0n) == None{} : Maybe<&2, Nat>}) ->
    {Search.seek(prefix ++ tail, needle, 0n) == Search.seek(prefix ++ tail, needle, Nat.sub(String.length(prefix), overlap)) : Maybe<&2, Nat>}:
  match short:
    case True{}:
      +p = String.length(prefix)
      +s = prefix ++ tail
      +hle = MNat.le_of_lt_succ(p, overlap,
        (%width : MNat.lt(p, _); e))
      %Equal.sym(Nat, Nat.sub(p, overlap), 0n, MNat.sub_eq_zero_of_le(p, overlap, hle)) :
        {Search.seek(s, needle, 0n) == Search.seek(s, needle, _) : Maybe<&2, Nat>}
      {==}
    case False{}:
      +p = String.length(prefix)
      +k = String.length(needle)
      +s = prefix ++ tail
      +h = MNat.le_of_not_lt(p, k, e)
      +le : MNat.le(1n+overlap, p) = (%width : MNat.le(_, p); h)
      +sub : {Nat.sub(p, overlap) == 1n+Nat.sub(p, k) : Nat} = (
        %Equal.sym(Nat, k, 1n+overlap, width) : {Nat.sub(p, overlap) == 1n+Nat.sub(p, _) : Nat}
        Prefix.after_prefix(p, overlap, le))
      %Equal.sym(Nat, Nat.sub(p, overlap), 1n+Nat.sub(p, k), sub) :
        {Search.seek(s, needle, 0n) == Search.seek(s, needle, _) : Maybe<&2, Nat>}
      exhausted(tail, needle, prefix, h, none)

def resume(+overlap: Nat, +needle: String, +prefix: String, +tail: String,
    width: {String.length(needle) == 1n+overlap : Nat},
    none: {Search.seek(prefix, needle, 0n) == None{} : Maybe<&2, Nat>}) ->
    {Search.seek(prefix ++ tail, needle, 0n) == Search.seek(prefix ++ tail, needle, Nat.sub(String.length(prefix), overlap)) : Maybe<&2, Nat>}:
  resume_if(Nat.is_lt(String.length(prefix), String.length(needle)), overlap, needle, prefix, tail, width, {==}, none)
