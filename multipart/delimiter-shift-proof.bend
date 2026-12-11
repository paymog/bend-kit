import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-slice-shift-proof.bend as SliceShift
import ./packed-suffix-extend-proof.bend as Suffix
import ./shifted-suffix-proof.bend as Shift
import ./drop-size-proof.bend as Size
import ./hit-span-proof.bend as Span
import ./delimiter-rank-proof.bend as Cut

def Cuts(+v: Bytes.View, +p: U32, +small: U32, +large: U32) -> Type:
  {B.append(Bytes.wire(Slice.slice(v, 0, p)), Bytes.wire(Slice.slice(Slice.drop(v, p), 0, small))) == Bytes.wire(Slice.slice(v, 0, large)) : B.Bytes} &
  {Bytes.wire(Slice.drop(v, large)) == Bytes.wire(Slice.drop(Slice.drop(v, p), small)) : B.Bytes}

def cuts(+v: Bytes.View, +p: U32, +i: U32, +j: U32, +bound: Nat, +cv: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    +pos: {U32.to_nat(j) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat}) -> Cuts(v, p, i, j):
  (SliceShift.prefix(v, p, i, j, bound, cv, room, wide, pos), SliceShift.tail(v, p, i, j, bound, cv, room, wide, pos))

def HitCuts(+v: Bytes.View, +p: U32, +i: U32, +w: U32) -> Type:
  {Suffix.kind(v, U32.add(p, i), w) == Suffix.kind(Slice.drop(v, p), i, w) : U32} &
  Cuts(v, p, i, U32.add(p, i)) &
  Cuts(v, p, U32.add(i, 1), U32.add(U32.add(p, i), 1)) &
  {Bytes.wire(Slice.drop(v, U32.add(U32.add(p, i), w))) == Bytes.wire(Slice.drop(Slice.drop(v, p), U32.add(i, w))) : B.Bytes}

def hit_cuts(+v: Bytes.View, +p: U32, +i: U32, +w: U32, +bound: Nat, +cv: Bytes.Canonical(v), +cr: Bytes.Canonical(Slice.drop(v, p)),
    +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    +pos: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat}, offsets: Shift.Offsets(p, i, w)) -> HitCuts(v, p, i, w):
  (+dw, one) = offsets
  +j = U32.add(p, i)
  (Shift.kind(v, p, i, w, bound, cv, room, wide, cr, dw),
    (cuts(v, p, i, j, bound, cv, room, wide, pos),
    (cuts(v, p, U32.add(i, 1), U32.add(j, 1), bound, cv, room, wide, one),
      SliceShift.tail(v, p, U32.add(i, w), U32.add(j, w), bound, cv, room, wide, dw))))

def found(+v: Bytes.View, +p: U32, +i: U32, +w: U32, +d: String, +bound: Nat, +cv: Bytes.Canonical(v),
    +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(d), bound),
    +width: {U32.to_nat(w) == String.length(d) : Nat}, +positive: N.le(1n, U32.to_nat(w)),
    +pos: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat},
    hit: {B.find(Bytes.wire(v), d) == (Bytes.wire(v), Some{U32.add(p, i)}) : B.Bytes & Maybe<&2, U32>},
    small: {B.find(Bytes.wire(Slice.drop(v, p)), d) == (Bytes.wire(Slice.drop(v, p)), Some{i}) : B.Bytes & Maybe<&2, U32>}) -> HitCuts(v, p, i, w):
  +t = Slice.drop(v, p)
  +clean = Cut.canonical(v, p, Slice.drop_facts(v, p, bound, cv, room, wide))
  hit_cuts(v, p, i, w, bound, cv, clean, room, wide, pos, Shift.offsets(v, p, i, w, bound, room, wide, positive, pos,
    Span.facts(t, d, i, w, bound, clean, Size.room(v, p, bound, room), wide, nf, width, positive, small),
    Span.facts(v, d, U32.add(p, i), w, bound, cv, room, wide, nf, width, positive, hit)))
