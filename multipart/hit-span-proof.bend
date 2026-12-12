import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-hit-proof.bend as Hit
import ./packed-append-proof.bend as Bytes
import ./packed-search-extend-proof.bend as Find

def before(+n: Nat, +bound: Nat, +fit: Bytes.room(n, bound), wide: N.le(bound, L.pow2(32n))) -> N.lt(n, L.pow2(32n)):
  N.lt_of_lt_of_le(n, bound, L.pow2(32n), N.lt_of_le_of_lt(n, Nat.add(n, 3n), bound, N.le_add_right(n, 3n), fit), wide)

def add(+i: U32, +w: U32, +n: Nat, +bound: Nat, wide: N.le(bound, L.pow2(32n)), fit: Bytes.room(n, bound),
    h: N.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), n)) -> {U32.to_nat(U32.add(i, w)) == Nat.add(U32.to_nat(i), U32.to_nat(w)) : Nat}:
  +a = Nat.add(U32.to_nat(i), U32.to_nat(w))
  L.u32_add_nat(i, w, N.lt_of_le_of_lt(a, n, L.pow2(32n), h, before(n, bound, fit, wide)))

def end_le(+i: U32, +w: U32, +n: Nat, +bound: Nat, wide: N.le(bound, L.pow2(32n)), fit: Bytes.room(n, bound),
    +h: N.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), n)) -> N.le(U32.to_nat(U32.add(i, w)), n):
  %Equal.sym(Nat, U32.to_nat(U32.add(i, w)), Nat.add(U32.to_nat(i), U32.to_nat(w)), add(i, w, n, bound, wide, fit, h)) : N.le(_, n)
  h

def Fits(+v: Bytes.View, +i: U32, +w: U32) -> Type:
  N.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), Bytes.count(v)) & N.le(U32.to_nat(i), Bytes.count(v)) &
    N.le(U32.to_nat(U32.add(i, 1)), Bytes.count(v)) & N.le(U32.to_nat(U32.add(i, w)), Bytes.count(v))

def facts(+v: Bytes.View, +needle: String, +i: U32, +w: U32, +bound: Nat,
    +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(needle), bound),
    width: {U32.to_nat(w) == String.length(needle) : Nat}, positive: N.le(1n, U32.to_nat(w)),
    found: {B.find(Bytes.wire(v), needle) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>}) -> Fits(v, i, w):
  +n = Bytes.count(v)
  +k = U32.to_nat(i)
  +s = Bytes.observe(v)
  +p = U32.to_nat(w)
  +e = Find.seek_hit(v, needle, i, found, Find.seek(v, needle, bound, valid, fit, wide, nf))
  +len : N.le(Nat.add(k, p), n) = (
    %Bytes.visible_length(v, bound, valid, fit, wide) : N.le(Nat.add(k, p), _)
    %Equal.sym(Nat, p, String.length(needle), width) : N.le(Nat.add(k, _), String.length(s))
    Hit.seek_bound(needle, s, k, e))
  +one = N.le_trans(Nat.add(k, 1n), Nat.add(k, p), n, N.add_le_add_left(1n, p, k, positive), len)
  (len, (N.le_trans(k, Nat.add(k, p), n, N.le_add_right(k, p), len),
    (end_le(i, 1, n, bound, wide, fit, one), end_le(i, w, n, bound, wide, fit, len))))
