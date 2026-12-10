import Base
import ./bits.bend as Bits
import ./LAWS.bend as Laws
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A
import ./field-proof.bend as Field
import ./huff-count-proof.bend as Count
import ./huff-count-nat-proof.bend as C
import ./huff-kraft.bend as K
import ./huff-length-proof.bend as Len
import ./huff-next-proof.bend as Next

def encoded(m: Maybe<&2, List<&2, Bits.Encoding>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{xs}:
      True{}

def next(msb: Bool, max: U32, +xs: List<&2, Bits.Code>, r: Array<U32> & Bool) ->
    {Laws.built(Bits.build.next(msb, max, xs, r)) == encoded(Bits.encode.next(xs, r)) : Bool}:
  match r:
    case (t, True{}):
      {==}
    case (t, False{}):
      {==}

def short(ok: Bool, msb: Bool, max: U32, +xs: List<&2, Bits.Code>) ->
    {Laws.built(Bits.build.short(ok, msb, max, xs)) == encoded(Bits.encode.short(ok, xs)) : Bool}:
  match ok:
    case True{}:
      next(msb, max, xs, Bits.next.go(17n, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, Bits.count(xs, Array.new(U32, 5n, 0)), 0)))
    case False{}:
      {==}

def codes(+msb: Bool, +xs: List<&2, Bits.Code>) ->
    {Laws.built(Bits.Huff.from_codes(msb, xs)) == encoded(Bits.Huff.encode_codes(xs)) : Bool}:
  +max = Bits.lens.max(xs, 0)
  short(U32.is_le(max, 16), msb, max, xs)

def lens(msb: Bool, lens: List<&2, U32>) ->
    {Laws.built(Bits.Huff.from_lens(msb, lens)) == encoded(Bits.Huff.encode_lens(lens)) : Bool}:
  codes(msb, Bits.codes(lens, 0))

def scale_one(+d: Nat) -> {K.scale(d, 1n) == L.pow2(d) : Nat}:
  %N.one_mul(L.pow2(d)) : {K.scale(d, 1n) == _ : Nat}
  K.scale_pow(d, 1n)

def room(+d: Nat, +limit: Nat, width: {L.pow2(32n) == limit : Nat}, h: N.lt(d, 32n)) -> N.lt(K.scale(d, 1n), limit):
  %Equal.sym(Nat, K.scale(d, 1n), L.pow2(d), scale_one(d)) : N.lt(_, limit)
  %width : N.lt(L.pow2(d), _)
  Field.pow2_lt(d, 32n, h)

def high(+limit: Nat, width: {L.pow2(32n) == limit : Nat}) -> N.lt(18n, limit):
  %width : N.lt(18n, _)
  N.lt_trans(18n, L.pow2(5n), L.pow2(32n), {==}, Field.pow2_lt(5n, 32n, {==}))

def hist_tree(xs: List<&2, Bits.Code>) -> A.Tree:
  Count.table(xs, A.zeros(5n))

def tally(+xs: List<&2, Bits.Code>, +limit: Nat, width: {L.pow2(32n) == limit : Nat},
    fit: N.lt(List.length(&2, Bits.Code, xs), limit), ok: Count.bounded(xs), +i: U32, bound: N.lt(U32.to_nat(i), 32n)) ->
    {U32.to_nat(A.get(hist_tree(xs), i)) == C.nat_tally(xs, U32.to_nat(i)) : Nat}:
  %Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, L.u32_from_to_nat(i)) :
    {U32.to_nat(A.get(Count.table(xs, A.zeros(5n)), i)) == C.tally(xs, _) : Nat}
  %Equal.sym(U32, A.get(Count.table(xs, A.zeros(5n)), i), Count.hits(xs, i, A.get(A.zeros(5n), i)),
    Count.read(xs, A.zeros(5n), i, bound, A.zeros_shape(5n), ok)) : {U32.to_nat(_) == C.tally(xs, i) : Nat}
  %Equal.sym(U32, A.get(A.zeros(5n), i), 0, A.zeros_get(5n, i)) : {U32.to_nat(Count.hits(xs, i, _)) == C.tally(xs, i) : Nat}
  C.exact(xs, i, 0, limit, width, fit)

type CountEvidence<-xs: List<&2, Bits.Code>> is Data:
  CheckedCounts{limit: Nat, width: {L.pow2(32n) == limit : Nat}, fit: N.lt(List.length(&2, Bits.Code, xs), limit), ok: {Len.lengths(xs) == True{} : Bool}}

def oracle(+xs: List<&2, Bits.Code>, ready: CountEvidence<xs>, +i: U32, bound: N.lt(U32.to_nat(i), 32n)) ->
    {U32.to_nat(A.get(hist_tree(xs), i)) == C.nat_tally(xs, U32.to_nat(i)) : Nat}:
  CheckedCounts{limit, width, fit, ok} = ready
  tally(xs, limit, width, fit, Len.bounded(xs, ok), i, bound)

def next_flag(msb: Bool, max: U32, xs: List<&2, Bits.Code>, r: Array<U32> & Bool) ->
    {Laws.built(Bits.build.next(msb, max, xs, r)) == Next.flag(r) : Bool}:
  match r:
    case (n, True{}):
      {==}
    case (n, False{}):
      {==}

def loop_exact(+f: Nat, +xs: List<&2, Bits.Code>, +limit: Nat, +width: {L.pow2(32n) == limit : Nat},
    fit: N.lt(List.length(&2, Bits.Code, xs), limit), ok: {Len.lengths(xs) == True{} : Bool},
    index_bound: N.le(f, 17n), slot_bound: N.lt(f, 32n)) ->
    {Next.flag(Bits.next.go(f, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, Bits.count(xs, Array.new(U32, 5n, 0)), 0))) ==
      K.accept(~List<&2, Bits.Code>, ~C.nat_tally, f, xs, 0n, 1n) : Bool}:
  %Equal.sym(Array<U32>, A.build(A.zeros(5n)), Array.new(U32, 5n, 0), A.zeros_bridge(5n)) :
    {Next.flag(Bits.next.go(f, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, Bits.count(xs, _), 0))) ==
      K.accept(~List<&2, Bits.Code>, ~C.nat_tally, f, xs, 0n, 1n) : Bool}
  +t = hist_tree(xs)
  %Equal.sym(Array<U32>, Bits.count(xs, A.build(A.zeros(5n))), A.build(t), Count.bridge(xs, A.zeros(5n))) :
    {Next.flag(Bits.next.go(f, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, _, 0))) ==
      K.accept(~List<&2, Bits.Code>, ~C.nat_tally, f, xs, 0n, 1n) : Bool}
  Next.live(~List<&2, Bits.Code>, ~C.nat_tally, ~hist_tree, ~(s => CountEvidence<s>), ~oracle,
    f, xs, CheckedCounts{limit, width, fit, ok}, 0, 1, 1, 0, Array.new(U32, 5n, 0), limit, width, high(limit, width), index_bound, {==}, room(f, limit, width, slot_bound))

def next_sound(+msb: Bool, +max: U32, +xs: List<&2, Bits.Code>, r: Array<U32> & Bool, +claim: Bool,
    e: {Next.flag(r) == claim : Bool}) -> {Laws.built(Bits.build.next(msb, max, xs, r)) == claim : Bool}:
  Equal.trans(Bool, Laws.built(Bits.build.next(msb, max, xs, r)), Next.flag(r), claim, next_flag(msb, max, xs, r), e)

def kraft_cut(+msb: Bool, +max: U32, +xs: List<&2, Bits.Code>, +limit: Nat, width: {L.pow2(32n) == limit : Nat},
    fit: N.lt(List.length(&2, Bits.Code, xs), limit), ok: {Len.lengths(xs) == True{} : Bool}) ->
    {Laws.built(Bits.build.short(True{}, msb, max, xs)) == Nat.is_le(K.demand(~List<&2, Bits.Code>, ~C.nat_tally, 17n, xs, 0n), K.capacity(17n, 1n)) : Bool}:
  %K.exact(~List<&2, Bits.Code>, ~C.nat_tally, 17n, xs, 0n, 1n) : {Laws.built(Bits.build.short(True{}, msb, max, xs)) == _ : Bool}
  next_sound(msb, max, xs, Bits.next.go(17n, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, Bits.count(xs, Array.new(U32, 5n, 0)), 0)),
    K.accept(~List<&2, Bits.Code>, ~C.nat_tally, 17n, xs, 0n, 1n), loop_exact(17n, xs, limit, width, fit, ok, {==}, {==}))

def valid_if(allowed: Bool, +msb: Bool, +max: U32, +xs: List<&2, Bits.Code>, +claim: Bool,
    +eq: {Len.lengths(xs) == allowed : Bool},
    yes: {Len.lengths(xs) == True{} : Bool} -> {Laws.built(Bits.build.short(True{}, msb, max, xs)) == claim : Bool}) ->
    {Laws.built(Bits.build.short(allowed, msb, max, xs)) == Bool.and(Len.lengths(xs), claim) : Bool}:
  match allowed:
    case True{}:
      %Equal.sym(Bool, Len.lengths(xs), True{}, eq) :
        {Laws.built(Bits.build.short(True{}, msb, max, xs)) == Bool.and(_, claim) : Bool}
      yes(eq)
    case False{}:
      %Equal.sym(Bool, Len.lengths(xs), False{}, eq) : {False{} == Bool.and(_, claim) : Bool}
      {==}

def kraft_slots(+msb: Bool, +max: U32, +xs: List<&2, Bits.Code>, +limit: Nat, width: {L.pow2(32n) == limit : Nat},
    +slots: Nat, cap: {K.capacity(17n, 1n) == slots : Nat},
    fit: N.lt(List.length(&2, Bits.Code, xs), limit), ok: {Len.lengths(xs) == True{} : Bool}) ->
    {Laws.built(Bits.build.short(True{}, msb, max, xs)) == Nat.is_le(K.demand(~List<&2, Bits.Code>, ~C.nat_tally, 17n, xs, 0n), slots) : Bool}:
  %cap : {Laws.built(Bits.build.short(True{}, msb, max, xs)) == Nat.is_le(K.demand(~List<&2, Bits.Code>, ~C.nat_tally, 17n, xs, 0n), _) : Bool}
  kraft_cut(msb, max, xs, limit, width, fit, ok)

def valid(allowed: Bool, +msb: Bool, +max: U32, +xs: List<&2, Bits.Code>, +limit: Nat, width: {L.pow2(32n) == limit : Nat},
    +slots: Nat, cap: {K.capacity(17n, 1n) == slots : Nat}, fit: N.lt(List.length(&2, Bits.Code, xs), limit), eq: {Len.lengths(xs) == allowed : Bool}) ->
    {Laws.built(Bits.build.short(allowed, msb, max, xs)) == Laws.kraft_ok(xs, slots) : Bool}:
  valid_if(allowed, msb, max, xs, Nat.is_le(K.demand(~List<&2, Bits.Code>, ~C.nat_tally, 17n, xs, 0n), slots),
    eq, yes => kraft_slots(msb, max, xs, limit, width, slots, cap, fit, yes))

def count_length(xs: List<&2, U32>, +i: U32) ->
    {List.length(&2, Bits.Code, Bits.codes(xs, i)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{k, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bits.Code, Bits.codes(t, U32.add(i, 1))), List.length(&2, U32, t), count_length(t, U32.add(i, 1)))

def Laws.huff_lens_valid(msb, lens, limit, width, slots, capacity, fit):
  +xs = Bits.codes(lens, 0)
  +max = Bits.lens.max(xs, 0)
  %Equal.sym(Bool, U32.is_le(max, 16), Len.lengths(xs), Len.max_exact(xs, 0)) :
    {Laws.built(Bits.build.short(_, msb, max, xs)) == Laws.kraft_ok(xs, slots) : Bool}
  valid(Len.lengths(xs), msb, max, xs, limit, width, slots, capacity,
    (%Equal.sym(Nat, List.length(&2, Bits.Code, xs), List.length(&2, U32, lens), count_length(lens, 0)) : N.lt(_, limit); fit), {==})
