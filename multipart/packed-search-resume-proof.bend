import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-proof.bend as Search
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./keep-proof.bend as Keep
import ./search-shift-proof.bend as Shift

def after_miss(+a: Bytes.View, +b: Bytes.View, +d: String, +k: U32, +bound: Nat, valid: Bytes.Canonical(a),
    fit: Bytes.room(Bytes.count(a), bound), wide: N.le(bound, L.pow2(32n)),
    none: {Search.seek(Bytes.observe(a), d, 0n) == None{} : Maybe<&2, Nat>},
    width: {String.length(d) == 1n+U32.to_nat(k) : Nat},
    joined: {Bytes.observe(Bytes.append(a, b)) == Bytes.observe(a) ++ Bytes.observe(b) : String},
    kept: {Bytes.observe(Slice.drop(a, Keep.cut(a, k))) == String.drop(Bytes.observe(a), U32.to_nat(Keep.cut(a, k))) : String},
    rest: {Bytes.observe(Bytes.append(Slice.drop(a, Keep.cut(a, k)), b)) == Bytes.observe(Slice.drop(a, Keep.cut(a, k))) ++ Bytes.observe(b) : String}) ->
    {Search.seek(Bytes.observe(Bytes.append(a, b)), d, 0n) ==
      Shift.shifted(U32.to_nat(Keep.cut(a, k)), Search.seek(Bytes.observe(Bytes.append(Slice.drop(a, Keep.cut(a, k)), b)), d, 0n)) : Maybe<&2, Nat>}:
  +s = Bytes.observe(a)
  +t = Bytes.observe(b)
  +j = U32.to_nat(Keep.cut(a, k))
  +u = Slice.drop(a, Keep.cut(a, k))
  +m = Nat.sub(String.length(s), U32.to_nat(k))
  eq : {j == m : Nat} = (
    %Equal.sym(Nat, String.length(s), Bytes.count(a), Bytes.visible_length(a, bound, valid, fit, wide)) : {j == Nat.sub(_, U32.to_nat(k)) : Nat}
    Keep.cut_nat(a, k))
  %Equal.sym(String, Bytes.observe(Bytes.append(a, b)), s ++ t, joined) :
    {Search.seek(_, d, 0n) == Shift.shifted(j, Search.seek(Bytes.observe(Bytes.append(u, b)), d, 0n)) : Maybe<&2, Nat>}
  %Equal.sym(String, Bytes.observe(Bytes.append(u, b)), Bytes.observe(u) ++ t, rest) :
    {Search.seek(s ++ t, d, 0n) == Shift.shifted(j, Search.seek(_, d, 0n)) : Maybe<&2, Nat>}
  %Equal.sym(String, Bytes.observe(u), String.drop(s, j), kept) :
    {Search.seek(s ++ t, d, 0n) == Shift.shifted(j, Search.seek(_ ++ t, d, 0n)) : Maybe<&2, Nat>}
  %Equal.sym(Nat, j, m, eq) : {Search.seek(s ++ t, d, 0n) == Shift.shifted(_, Search.seek(String.drop(s, _) ++ t, d, 0n)) : Maybe<&2, Nat>}
  Shift.after_miss(s, t, d, U32.to_nat(k), N.sub_le(String.length(s), U32.to_nat(k)), width, none)

def finish(+a: Bytes.View, +b: Bytes.View, +d: String, +k: U32, +bound: Nat, valid: Bytes.Canonical(a),
    fit: Bytes.room(Bytes.count(a), bound), wide: N.le(bound, L.pow2(32n)),
    none: {Search.seek(Bytes.observe(a), d, 0n) == None{} : Maybe<&2, Nat>}, width: {String.length(d) == 1n+U32.to_nat(k) : Nat},
    joined: {Bytes.observe(Bytes.append(a, b)) == Bytes.observe(a) ++ Bytes.observe(b) : String},
    kept: {Bytes.observe(Slice.drop(a, Keep.cut(a, k))) == String.drop(Bytes.observe(a), U32.to_nat(Keep.cut(a, k))) : String},
    tail: Bytes.Facts(Slice.drop(a, Keep.cut(a, k)), b)) ->
    {Search.seek(Bytes.observe(Bytes.append(a, b)), d, 0n) ==
      Shift.shifted(U32.to_nat(Keep.cut(a, k)), Search.seek(Bytes.observe(Bytes.append(Slice.drop(a, Keep.cut(a, k)), b)), d, 0n)) : Maybe<&2, Nat>}:
  (len, (text, clean)) = tail
  after_miss(a, b, d, k, bound, valid, fit, wide, none, width, joined, kept, text)

def both(+a: Bytes.View, +b: Bytes.View, +d: String, +k: U32, +bound: Nat, +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b),
    +wide: N.le(bound, L.pow2(32n)), +fit: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    none: {Search.seek(Bytes.observe(a), d, 0n) == None{} : Maybe<&2, Nat>}, width: {String.length(d) == 1n+U32.to_nat(k) : Nat},
    original: Bytes.Facts(a, b), suffix: Slice.DropFacts(a, Keep.cut(a, k))) ->
    {Search.seek(Bytes.observe(Bytes.append(a, b)), d, 0n) ==
      Shift.shifted(U32.to_nat(Keep.cut(a, k)), Search.seek(Bytes.observe(Bytes.append(Slice.drop(a, Keep.cut(a, k)), b)), d, 0n)) : Maybe<&2, Nat>}:
  match original suffix:
    case Tuple{len, Tuple{text, valid}} Tuple{drop_text, clean}:
      +j = Keep.cut(a, k)
      +r = Slice.drop(a, j)
      +h = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), fit)
      +rfit = Bytes.room_le(Nat.add(Bytes.count(r), Bytes.count(b)), Nat.add(Bytes.count(a), Bytes.count(b)), bound,
        N.add_le_add_right(Bytes.count(r), Bytes.count(a), Bytes.count(b), Slice.size_le(a, j, 4294967295)), fit)
      finish(a, b, d, k, bound, ha, h, wide, none, width, text, drop_text, Bytes.facts(r, b, bound, clean, hb, rfit, wide))

def resume(+a: Bytes.View, +b: Bytes.View, +d: String, +k: U32, +bound: Nat, +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b),
    +wide: N.le(bound, L.pow2(32n)), +fit: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    none: {Search.seek(Bytes.observe(a), d, 0n) == None{} : Maybe<&2, Nat>}, width: {String.length(d) == 1n+U32.to_nat(k) : Nat}) ->
    {Search.seek(Bytes.observe(Bytes.append(a, b)), d, 0n) ==
      Shift.shifted(U32.to_nat(Keep.cut(a, k)), Search.seek(Bytes.observe(Bytes.append(Slice.drop(a, Keep.cut(a, k)), b)), d, 0n)) : Maybe<&2, Nat>}:
  +ar = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), fit)
  both(a, b, d, k, bound, ha, hb, wide, fit, none, width, Bytes.facts(a, b, bound, ha, hb, fit, wide),
    Slice.drop_facts(a, Keep.cut(a, k), bound, ha, ar, wide))
