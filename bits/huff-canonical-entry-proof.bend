import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-active-width-proof.bend as Active
import ./huff-bands-proof.bend as Bands
import ./huff-count-nat-proof.bend as Count
import ./huff-cursors-proof.bend as C
import ./huff-initial-cursor-proof.bend as Initial
import ./huff-length-proof.bend as Len
import ./huff-plan-bands-proof.bend as Plan
import ./huff-plan-membership-proof.bend as Member
import ./huff-rank-proof.bend as Rank

type Entry<-xs: List<&2, B.Code>, -len: U32, -code: U32, -rank: Nat> is Data:
  Canonical{nonzero: N.lt(0n, U32.to_nat(len)), below_max: N.le(U32.to_nat(len), U32.to_nat(B.lens.max(xs, 0))), width: N.lt(U32.to_nat(len), 17n),
    bucket_fit: N.lt(rank, Count.nat_tally(xs, U32.to_nat(len))),
    ordinal: {U32.to_nat(code) == Nat.add(Bands.start(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(len), xs), rank) : Nat},
    value_fit: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len)))}

def max_fits(+xs: List<&2, B.Code>, ok: {Len.lengths(xs) == True{} : Bool}) -> N.le(U32.to_nat(B.lens.max(xs, 0)), 16n):
  +m = B.lens.max(xs, 0)
  %L.u32_is_le_nat(m, 16) : {_ == True{} : Bool}
  %Equal.sym(Bool, U32.is_le(m, 16), Bool.and(U32.is_le(0, 16), Len.lengths(xs)), Len.max_exact(xs, 0)) : {_ == True{} : Bool}
  ok

def bound(+xs: List<&2, B.Code>, +len: U32, +code: U32, +rank: Nat, +nonzero: N.lt(0n, U32.to_nat(len)),
    below: N.le(U32.to_nat(len), U32.to_nat(B.lens.max(xs, 0))), width: N.lt(U32.to_nat(len), 17n),
    limit: N.le(Bands.finish(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(len), xs), L.pow2(U32.to_nat(len))),
    known: Member.Indexed<Count.nat_tally(xs, U32.to_nat(len)), Bands.start(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(len), xs), rank, U32.to_nat(code)>) -> Entry<xs, len, code, rank>:
  Member.AtRank{+fits, +e} = known
  +l = U32.to_nat(len)
  +base = Bands.start(~List<&2, B.Code>, ~Count.nat_tally, l, xs)
  fit : N.lt(U32.to_nat(code), L.pow2(l)) =
    (%Equal.sym(Nat, U32.to_nat(code), Nat.add(base, rank), e) : N.lt(_, L.pow2(l));
     N.lt_of_lt_of_le(Nat.add(base, rank), Bands.finish(~List<&2, B.Code>, ~Count.nat_tally, l, xs), L.pow2(l),
       N.add_lt_add_left(rank, Count.nat_tally(xs, l), base, fits), limit))
  Canonical{nonzero, below, width, fits, e, fit}

def with_len(+xs: List<&2, B.Code>, +n: A.Tree, +i: Nat, +sym: U32, +len: U32, +code: U32, +limit: Nat, +word: {L.pow2(32n) == limit : Nat},
    +short: N.lt(List.length(&2, B.Code, xs), limit), +ok: {Len.lengths(xs) == True{} : Bool}, +success: {C.build(xs) == C.CursorTable{n, True{}} : C.Cursors},
    h: N.lt(0n, U32.to_nat(len)) & N.le(U32.to_nat(len), U32.to_nat(B.lens.max(xs, 0))),
    at: Member.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code})) -> Entry<xs, len, code, Member.count_before(C.ordered(xs, n), i, len)>:
  (+nonzero, +below) = h
  +l = U32.to_nat(len)
  +max = U32.to_nat(B.lens.max(xs, 0))
  +base = Bands.start(~List<&2, B.Code>, ~Count.nat_tally, l, xs)
  +count = Count.nat_tally(xs, l)
  +width = N.lt_succ_of_le(l, 16n, N.le_trans(l, max, 16n, below, max_fits(xs, ok)))
  bucket : {Rank.values(C.ordered(xs, n), len) == Rank.consecutive(count, base) : List<&2, Nat>} = Plan.bucket(xs, n, len, limit, word, short, ok, success, nonzero, width)
  +valid = Initial.finish(xs, l, width, Initial.accepted(xs, n, limit, word, short, ok, success))
  bound(xs, len, code, Member.count_before(C.ordered(xs, n), i, len), nonzero, below, width, valid,
    Member.ranks(C.ordered(xs, n), i, sym, len, code, count, base, bucket, at))

def cert(+xs: List<&2, B.Code>, +n: A.Tree, +i: Nat, +sym: U32, +len: U32, +code: U32, +limit: Nat, word: {L.pow2(32n) == limit : Nat},
    short: N.lt(List.length(&2, B.Code, xs), limit), ok: {Len.lengths(xs) == True{} : Bool}, success: {C.build(xs) == C.CursorTable{n, True{}} : C.Cursors},
    positions: Member.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code}) & Member.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code})) ->
    Entry<xs, len, code, Member.count_before(C.ordered(xs, n), i, len)>:
  (a, b) = positions
  with_len(xs, n, i, sym, len, code, limit, word, short, ok, success,
    Active.at(C.ordered(xs, n), i, sym, len, code, B.lens.max(xs, 0), a, Active.active(xs, n, 0)), b)
