import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-bands-proof.bend as Bands
import ./huff-count-nat-proof.bend as Count
import ./huff-kraft.bend as K
import ./huff-next-proof.bend as Next
import ./huff-validation-proof.bend as V
import ./huff-cursors-proof.bend as C
import ./huff-length-proof.bend as Len
import ./huff-cursor-frame-proof.bend as Frame
import ./huff-canonical-step.bend as Step
import ./huff-start-proof.bend as Start

def accepted(+xs: List<&2, B.Code>, +n: A.Tree, +limit: Nat, width: {L.pow2(32n) == limit : Nat},
    fit: N.lt(List.length(&2, B.Code, xs), limit), ok: {Len.lengths(xs) == True{} : Bool}, e: {C.build(xs) == C.CursorTable{n, True{}} : C.Cursors}) ->
    {K.accept(~List<&2, B.Code>, ~Count.nat_tally, 17n, xs, 0n, 1n) == True{} : Bool}:
  %V.loop_exact(17n, xs, limit, width, fit, ok, {==}, {==}) : {_ == True{} : Bool}
  %Equal.sym(Array<U32> & Bool, B.next.go(17n, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, B.count(xs, Array.new(U32, 5n, 0)), 0)), C.reify(C.build(xs)), C.build_bridge(xs)) :
    {Next.flag(_) == True{} : Bool}
  %Equal.sym(C.Cursors, C.build(xs), C.CursorTable{n, True{}}, e) : {Next.flag(C.reify(_)) == True{} : Bool}
  {==}

def difference(+j: Nat, h: N.lt(0n, j)) -> {j == Nat.add(Nat.sub(j, 1n), 1n) : Nat}:
  +d = Nat.sub(j, 1n)
  Equal.trans(Nat, j, Nat.add(1n, d), Nat.add(d, 1n),
    Equal.sym(Nat, Nat.add(1n, d), j, N.add_sub_of_le(1n, j, N.succ_le_of_lt(0n, j, h))), N.add_comm(1n, d))

def initial_at(+f: Nat, +xs: List<&2, B.Code>, +limit: Nat, +width: {L.pow2(32n) == limit : Nat},
    fit: N.lt(List.length(&2, B.Code, xs), limit), ok: {Len.lengths(xs) == True{} : Bool},
    +j: U32, nonempty: N.lt(0n, U32.to_nat(j)), range: N.lt(U32.to_nat(j), f),
    budget: N.le(f, 17n), depth: N.lt(f, 32n), yes: {K.accept(~List<&2, B.Code>, ~Count.nat_tally, f, xs, 0n, 1n) == True{} : Bool}) ->
    {U32.to_nat(A.get(Frame.tree(C.next(f, 1, 0, 0, 1, True{}, A.zeros(5n), V.hist_tree(xs))), j)) == Bands.start(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(j), xs) : Nat}:
  +k = U32.to_nat(j)
  +d = Nat.sub(k, 1n)
  Start.walk(~List<&2, B.Code>, ~Count.nat_tally, ~V.hist_tree, ~(s => V.CountEvidence<s>), ~V.oracle,
    d, f, xs, V.CheckedCounts{limit, width, fit, ok}, 1, 0, 0, 1, True{}, A.zeros(5n), j, limit, width, V.high(limit, width), budget, {==},
    N.lt_of_le_of_lt(d, k, f, N.sub_le(k, 1n), range), difference(k, nonempty), A.zeros_shape(5n), {==},
    V.room(f, limit, width, depth), yes)

def start(+xs: List<&2, B.Code>, +n: A.Tree, +limit: Nat, +width: {L.pow2(32n) == limit : Nat},
    +fit: N.lt(List.length(&2, B.Code, xs), limit), +ok: {Len.lengths(xs) == True{} : Bool}, +e: {C.build(xs) == C.CursorTable{n, True{}} : C.Cursors},
    +j: U32, nonempty: N.lt(0n, U32.to_nat(j)), range: N.lt(U32.to_nat(j), 17n)) ->
    {U32.to_nat(A.get(n, j)) == Bands.start(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(j), xs) : Nat}:
  %e : {U32.to_nat(A.get(Frame.tree(_), j)) == Bands.start(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(j), xs) : Nat}
  initial_at(17n, xs, limit, width, fit, ok, j, nonempty, range, {==}, {==}, accepted(xs, n, limit, width, fit, ok, e))

def finish(+xs: List<&2, B.Code>, +j: Nat, h: N.lt(j, 17n), accepted: {K.accept(~List<&2, B.Code>, ~Count.nat_tally, 17n, xs, 0n, 1n) == True{} : Bool}) ->
    N.le(Bands.finish(~List<&2, B.Code>, ~Count.nat_tally, j, xs), L.pow2(j)):
  %N.add_zero(j) : N.le(Bands.finish(~List<&2, B.Code>, ~Count.nat_tally, _, xs), L.pow2(_))
  Step.band_fits(~List<&2, B.Code>, ~Count.nat_tally, j, 17n, xs, 0n, 1n, h, {==}, accepted)
