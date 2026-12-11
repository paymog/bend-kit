import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-drop-append-proof.bend as Drop
import ./chunk-parts-proof.bend as Parts
import ./encode-frame-proof.bend as Enc
import ./drop-size-proof.bend as Size
import ./step-rank-proof.bend as Rank

def count_of(b: B.Bytes) -> Nat:
  B.Bytes{n, t} = b
  U32.to_nat(n)

def count_equal(a: Bytes.View, b: Bytes.View, same: {Bytes.wire(a) == Bytes.wire(b) : B.Bytes}) ->
    {Bytes.count(a) == Bytes.count(b) : Nat}:
  Bytes.View{+i, +t} = a
  Bytes.View{+j, +u} = b
  Equal.cong(B.Bytes, Nat, count_of, Bytes.wire(Bytes.View{i, t}), Bytes.wire(Bytes.View{j, u}), same)

def FuelFits(+v: Bytes.View, +bound: Nat) -> Data:
  N.lt(Nat.add(Bytes.count(v), 8n), bound)

def fuel_le(+v: Bytes.View, +a: Bytes.View, +bound: Nat, h: N.le(Bytes.count(v), Bytes.count(a)), fit: FuelFits(a, bound)) -> FuelFits(v, bound):
  N.lt_of_le_of_lt(Nat.add(Bytes.count(v), 8n), Nat.add(Bytes.count(a), 8n), bound, N.add_le_add_right(Bytes.count(v), Bytes.count(a), 8n, h), fit)

def slim_parts(+ps: List<&2, Enc.Part>, +qs: List<&2, Enc.Part>, +v: Bytes.View, +bound: Nat,
    le: N.le(Parts.size(qs), Parts.size(ps)), fit: Parts.WithPending(ps, v, bound)) -> Parts.WithPending(qs, v, bound):
  +n = Bytes.count(v)
  Bytes.room_le(Nat.add(Parts.size(qs), n), Nat.add(Parts.size(ps), n), bound, N.add_le_add_right(Parts.size(qs), Parts.size(ps), n, le), fit)

def slim_pending(+ps: List<&2, Enc.Part>, +v: Bytes.View, +a: Bytes.View, +bound: Nat,
    le: N.le(Bytes.count(v), Bytes.count(a)), fit: Parts.WithPending(ps, a, bound)) -> Parts.WithPending(ps, v, bound):
  +n = Parts.size(ps)
  Bytes.room_le(Nat.add(n, Bytes.count(v)), Nat.add(n, Bytes.count(a)), bound, N.add_le_add_left(Bytes.count(v), Bytes.count(a), n, le), fit)

def EqualCut(+v: Bytes.View, +x: Bytes.View, +j: U32) -> Data:
  {Bytes.wire(Slice.drop(Bytes.append(v, x), j)) == Bytes.wire(Bytes.append(Slice.drop(v, j), x)) : B.Bytes}

def bridge(+v: Bytes.View, +x: Bytes.View, +j: U32, +bound: Nat, +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +wide: N.le(bound, L.pow2(32n)),
    room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), bound), inside: N.le(U32.to_nat(j), Bytes.count(v))) -> EqualCut(v, x, j):
  %Bytes.bridge(Slice.drop(v, j), x) : {Bytes.wire(Slice.drop(Bytes.append(v, x), j)) == _ : B.Bytes}
  Drop.append(v, x, j, bound, wide, cv, cx, room, inside)

def smaller_cut(+v: Bytes.View, +x: Bytes.View, +j: U32, h: EqualCut(v, x, j)) -> N.le(Bytes.count(Bytes.append(Slice.drop(v, j), x)), Bytes.count(Bytes.append(v, x))):
  +full = Bytes.append(v, x)
  +old = Slice.drop(full, j)
  +new = Bytes.append(Slice.drop(v, j), x)
  %count_equal(old, new, h) : N.le(_, Bytes.count(full))
  Slice.size_le(full, j, 4294967295)

def bound_cut(+v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>, +j: U32, +bound: Nat, h: EqualCut(v, x, j),
    fit: Parts.WithPending(ps, Slice.drop(Bytes.append(v, x), j), bound)) -> Parts.WithPending(ps, Bytes.append(Slice.drop(v, j), x), bound):
  %count_equal(Slice.drop(Bytes.append(v, x), j), Bytes.append(Slice.drop(v, j), x), h) : Bytes.room(Nat.add(Parts.size(ps), _), bound)
  fit

def rank_cut(+st: Mp.Stage, +next: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +j: U32, +bound: Nat, same: EqualCut(v, x, j),
    valid: Bytes.Canonical(Bytes.append(v, x)), fit: Bytes.room(Bytes.count(Bytes.append(v, x)), bound), wide: N.le(bound, L.pow2(32n)),
    inside: N.le(U32.to_nat(j), Bytes.count(Bytes.append(v, x))), cost: N.lt(Rank.credit(next), Nat.add(Rank.credit(st), U32.to_nat(j)))) ->
    N.lt(Rank.rank(next, Bytes.append(Slice.drop(v, j), x)), Rank.rank(st, Bytes.append(v, x))):
  %count_equal(Slice.drop(Bytes.append(v, x), j), Bytes.append(Slice.drop(v, j), x), same) :
    N.lt(Nat.add(Rank.credit(next), _), Rank.rank(st, Bytes.append(v, x)))
  Rank.cut(st, next, Bytes.append(v, x), j, bound, valid, fit, wide, inside, cost)
