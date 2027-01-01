import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-slice-shift-proof.bend as Shift
import ./pause-search-proof.bend as Text
import ./packed-suffix-extend-proof.bend as Suffix
import ./hit-span-proof.bend as Span
import ./drop-size-proof.bend as Size

def add_pos(+v: Bytes.View, +p: U32, +i: U32, +w: U32, +bound: Nat, +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    right: N.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), Bytes.count(Slice.drop(v, p))),
    left: N.le(Nat.add(U32.to_nat(U32.add(p, i)), U32.to_nat(w)), Bytes.count(v)),
    offset: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat}) ->
    {U32.to_nat(U32.add(U32.add(p, i), w)) == Nat.add(U32.to_nat(p), U32.to_nat(U32.add(i, w))) : Nat}:
  +a = U32.to_nat(p)
  +b = U32.to_nat(i)
  +c = U32.to_nat(w)
  +j = U32.add(p, i)
  +k = U32.add(i, w)
  %Equal.sym(Nat, U32.to_nat(U32.add(j, w)), Nat.add(U32.to_nat(j), c), Span.add(j, w, Bytes.count(v), bound, wide, room, left)) :
    {_ == Nat.add(a, U32.to_nat(k)) : Nat}
  %Equal.sym(Nat, U32.to_nat(k), Nat.add(b, c), Span.add(i, w, Bytes.count(Slice.drop(v, p)), bound, wide, Size.room(v, p, bound, room), right)) :
    {Nat.add(U32.to_nat(j), c) == Nat.add(a, _) : Nat}
  %Equal.sym(Nat, U32.to_nat(j), Nat.add(a, b), offset) : {Nat.add(_, c) == Nat.add(a, Nat.add(b, c)) : Nat}
  N.add_assoc(a, b, c)

def from_drop(+v: Bytes.View, +p: U32, +i: U32, +w: U32, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), pos: {U32.to_nat(U32.add(U32.add(p, i), w)) == Nat.add(U32.to_nat(p), U32.to_nat(U32.add(i, w))) : Nat},
    full: Slice.DropFacts(v, U32.add(U32.add(p, i), w)), sub: Slice.DropFacts(Slice.drop(v, p), U32.add(i, w))) ->
    {Suffix.kind(v, U32.add(p, i), w) == Suffix.kind(Slice.drop(v, p), i, w) : U32}:
  (lf, lc) = full
  (rf, rc) = sub
  +r = Slice.drop(v, p)
  +j = U32.add(U32.add(p, i), w)
  +k = U32.add(i, w)
  +a = Slice.drop(v, j)
  +b = Slice.drop(r, k)
  %lf : {Mp.suffix.win(String.take(_, 64n)) == Suffix.kind(r, i, w) : U32}
  %rf : {Mp.suffix.win(String.take(Bytes.observe(a), 64n)) == Mp.suffix.win(String.take(_, 64n)) : U32}
  %Equal.sym(String, Bytes.observe(a), Bytes.observe(b), Text.observe(a, b, Shift.tail(v, p, k, j, bound, valid, room, wide, pos))) :
    {Mp.suffix.win(String.take(_, 64n)) == Mp.suffix.win(String.take(Bytes.observe(b), 64n)) : U32}
  {==}

def kind(+v: Bytes.View, +p: U32, +i: U32, +w: U32, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), r_valid: Bytes.Canonical(Slice.drop(v, p)), pos: {U32.to_nat(U32.add(U32.add(p, i), w)) == Nat.add(U32.to_nat(p), U32.to_nat(U32.add(i, w))) : Nat}) ->
    {Suffix.kind(v, U32.add(p, i), w) == Suffix.kind(Slice.drop(v, p), i, w) : U32}:
  +r = Slice.drop(v, p)
  from_drop(v, p, i, w, bound, valid, room, wide, pos, Slice.drop_facts(v, U32.add(U32.add(p, i), w), bound, valid, room, wide),
    Slice.drop_facts(r, U32.add(i, w), bound, r_valid, Size.room(v, p, bound, room), wide))

def one_span(+v: Bytes.View, +i: U32, +w: U32, +positive: N.le(1n, U32.to_nat(w)),
    full: N.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), Bytes.count(v))) -> N.le(Nat.add(U32.to_nat(i), 1n), Bytes.count(v)):
  +k = U32.to_nat(i)
  +m = U32.to_nat(w)
  N.le_trans(Nat.add(k, 1n), Nat.add(k, m), Bytes.count(v), N.add_le_add_left(1n, m, k, positive), full)

def Offsets(+p: U32, +i: U32, +w: U32) -> Type:
  {U32.to_nat(U32.add(U32.add(p, i), w)) == Nat.add(U32.to_nat(p), U32.to_nat(U32.add(i, w))) : Nat} &
  {U32.to_nat(U32.add(U32.add(p, i), 1)) == Nat.add(U32.to_nat(p), U32.to_nat(U32.add(i, 1))) : Nat}

def offsets(+v: Bytes.View, +p: U32, +i: U32, +w: U32, +bound: Nat, +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    +positive: N.le(1n, U32.to_nat(w)), +base: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat},
    small: Span.Fits(Slice.drop(v, p), i, w), large: Span.Fits(v, U32.add(p, i), w)) -> Offsets(p, i, w):
  (+r, r_rest) = small
  (+l, l_rest) = large
  +t = Slice.drop(v, p)
  +j = U32.add(p, i)
  (add_pos(v, p, i, w, bound, room, wide, r, l, base),
    add_pos(v, p, i, 1, bound, room, wide, one_span(t, i, w, positive, r), one_span(v, j, w, positive, l), base))
