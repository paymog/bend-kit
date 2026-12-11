import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./chunk-delimiter-active-proof.bend as Act
import ./delimiter-action-proof.bend as Action
import ./delimiter-extend-proof.bend as Delim
import ./hit-span-proof.bend as Span
import ./step-rank-proof.bend as Rank
import ./shifted-suffix-proof.bend as Shift

type Bounds<-v: Bytes.View, -i: U32, -w: U32> is Data:
  HitBounds{span: N.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), Bytes.count(v)), pos: N.le(U32.to_nat(i), Bytes.count(v)),
    one: N.le(U32.to_nat(U32.add(i, 1)), Bytes.count(v)), last: N.le(U32.to_nat(U32.add(i, w)), Bytes.count(v))}

def bounds(+v: Bytes.View, +i: U32, +w: U32, h: Span.Fits(v, i, w)) -> Bounds<v, i, w>:
  (span, (pos, (one, last))) = h
  HitBounds{span, pos, one, last}

def span(+v: Bytes.View, +i: U32, +w: U32, h: Bounds<v, i, w>) -> N.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), Bytes.count(v)):
  HitBounds{span, pos, one, last} = h
  span

def pos(+v: Bytes.View, +i: U32, +w: U32, h: Bounds<v, i, w>) -> N.le(U32.to_nat(i), Bytes.count(v)):
  HitBounds{span, pos, one, last} = h
  pos

def fits(+v: Bytes.View, +i: U32, +w: U32, h: Bounds<v, i, w>) -> Span.Fits(v, i, w):
  HitBounds{span, pos, one, last} = h
  (span, (pos, (one, last)))

def paid(+before: Bool, +close: Bool, +v: Bytes.View, +i: U32, +w: U32, +bound: Nat, +valid: Bytes.Canonical(v),
    +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)), credit: N.lt(2n, U32.to_nat(w)), +h: Bounds<v, i, w>) ->
    N.lt(Rank.rank(Act.stage(before, close), Slice.drop(v, Action.consumed(Act.how(close), i, w))), Rank.rank(Delim.prefix_case(before), v)):
  Rank.cut(Delim.prefix_case(before), Act.stage(before, close), v, Action.consumed(Act.how(close), i, w), bound, valid, fit, wide,
    Act.offset(close, v, i, w, fits(v, i, w, h)), Act.pay(close, before, v, i, w, bound, fit, wide, credit, fits(v, i, w, h)))

def byte_pos(+v: Bytes.View, +p: U32, +i: U32, +w: U32, +bound: Nat, fit: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    +positive: N.le(1n, U32.to_nat(w)), offset: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat},
    small: Bounds<Slice.drop(v, p), i, w>, full: Bounds<v, U32.add(p, i), w>) ->
    {U32.to_nat(U32.add(U32.add(p, i), 1)) == Nat.add(U32.to_nat(p), U32.to_nat(U32.add(i, 1))) : Nat}:
  +r = Slice.drop(v, p)
  +j = U32.add(p, i)
  Shift.add_pos(v, p, i, 1, bound, fit, wide, Shift.one_span(r, i, w, positive, span(r, i, w, small)),
    Shift.one_span(v, j, w, positive, span(v, j, w, full)), offset)
