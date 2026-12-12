import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./field-proof.bend as Field
import ./huff-bands-proof.bend as Bands
import ./huff-count-nat-proof.bend as Count
import ./huff-cursors-proof.bend as C
import ./huff-cursor-frame-proof.bend as Frame
import ./huff-initial-cursor-proof.bend as Initial
import ./huff-length-proof.bend as Len
import ./huff-rank-proof.bend as Rank
import ./huff-validation-proof.bend as V

def allocated(+xs: List<&2, B.Code>, +n: A.Tree, e: {C.build(xs) == C.CursorTable{n, True{}} : C.Cursors}) -> A.shape(5n, n):
  %e : A.shape(5n, Frame.tree(_))
  Frame.shape(17n, 1, 0, 0, 1, True{}, A.zeros(5n), V.hist_tree(xs), A.zeros_shape(5n))

def tally_cast(+xs: List<&2, B.Code>, +j: U32) -> {Count.nat_tally(xs, U32.to_nat(j)) == Count.tally(xs, j) : Nat}:
  Equal.cong(U32, Nat, q => Count.tally(xs, q), U32.from_nat(U32.to_nat(j)), j, L.u32_from_to_nat(j))

def strictly_below(+j: Nat, +limit: Nat, e: {L.pow2(32n) == limit : Nat}, h: N.lt(j, 32n)) -> N.lt(L.pow2(j), limit):
  %e : N.lt(L.pow2(j), _)
  Field.pow2_lt(j, 32n, h)

def rank_bound(+xs: List<&2, B.Code>, +n: A.Tree, +q: U32, +limit: Nat,
    es: {U32.to_nat(A.get(n, q)) == Bands.start(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(q), xs) : Nat},
    fits: N.le(Bands.finish(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(q), xs), L.pow2(U32.to_nat(q))), room: N.lt(L.pow2(U32.to_nat(q)), limit)) ->
    N.lt(Nat.add(U32.to_nat(A.get(n, q)), Count.tally(xs, q)), limit):
  +k = U32.to_nat(q)
  %Equal.sym(Nat, U32.to_nat(A.get(n, q)), Bands.start(~List<&2, B.Code>, ~Count.nat_tally, k, xs), es) : N.lt(Nat.add(_, Count.tally(xs, q)), limit)
  %tally_cast(xs, q) : N.lt(Nat.add(Bands.start(~List<&2, B.Code>, ~Count.nat_tally, k, xs), _), limit)
  N.lt_of_le_of_lt(Bands.finish(~List<&2, B.Code>, ~Count.nat_tally, k, xs), L.pow2(k), limit, fits, room)

def bucket(+xs: List<&2, B.Code>, +n: A.Tree, +q: U32, +limit: Nat, +width: {L.pow2(32n) == limit : Nat},
    +fit: N.lt(List.length(&2, B.Code, xs), limit), +ok: {Len.lengths(xs) == True{} : Bool}, +e: {C.build(xs) == C.CursorTable{n, True{}} : C.Cursors},
    nonzero: N.lt(0n, U32.to_nat(q)), +hq: N.lt(U32.to_nat(q), 17n)) ->
    {Rank.values(C.ordered(xs, n), q) == Rank.consecutive(Count.nat_tally(xs, U32.to_nat(q)), Bands.start(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(q), xs)) : List<&2, Nat>}:
  +k = U32.to_nat(q)
  +hs = Initial.start(xs, n, limit, width, fit, ok, e, q, nonzero, hq)
  +small = N.lt_trans(k, 17n, 32n, hq, {==})
  %hs : {Rank.values(C.ordered(xs, n), q) == Rank.consecutive(Count.nat_tally(xs, k), _) : List<&2, Nat>}
  %Equal.sym(Nat, Count.nat_tally(xs, k), Count.tally(xs, q), tally_cast(xs, q)) :
    {Rank.values(C.ordered(xs, n), q) == Rank.consecutive(_, U32.to_nat(A.get(n, q))) : List<&2, Nat>}
  Rank.exact(xs, n, q, limit, width, small, allocated(xs, n, e), Len.bounded(xs, ok),
    rank_bound(xs, n, q, limit, hs, Initial.finish(xs, k, hq, Initial.accepted(xs, n, limit, width, fit, ok, e)), strictly_below(k, limit, width, small)))
