import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-bands-proof.bend as Bands
import ./huff-assignment-bounds-proof.bend as Bounds
import ./huff-canonical-entry-proof.bend as Entry
import ./huff-count-nat-proof.bend as Count
import ./huff-cursors-proof.bend as C
import ./huff-depth-proof.bend as Depth
import ./huff-fill-proof.bend as Fill
import ./huff-length-proof.bend as Len
import ./huff-plan-membership-proof.bend as Member
import ./huff-root-preservation-proof.bend as Root

type Valid<-xs: List<&2, B.Code>, -cursor: A.Tree, -limit: Nat> is Data:
  Accepted{word: {L.pow2(32n) == limit : Nat}, fit: N.lt(List.length(&2, B.Code, xs), limit), widths: {Len.lengths(xs) == True{} : Bool},
    ready: {C.build(xs) == C.CursorTable{cursor, True{}} : C.Cursors}}

def certificate(+xs: List<&2, B.Code>, +cursor: A.Tree, +limit: Nat, +i: Nat, +sym: U32, +len: U32, +code: U32,
    accepted: Valid<xs, cursor, limit>, at: Member.At(~B.Encoding, C.ordered(xs, cursor), i, B.Encoding{sym, len, code})) ->
    Entry.Entry<xs, len, code, Member.count_before(C.ordered(xs, cursor), i, len)>:
  Accepted{word, fit, widths, ready} = accepted
  Entry.cert(xs, cursor, i, sym, len, code, limit, word, fit, widths, ready, Member.copy(~B.Encoding, C.ordered(xs, cursor), i, B.Encoding{sym, len, code}, at))

def in_plan(+xs: List<&2, B.Code>, +cursor: A.Tree, +limit: Nat, +rev: List<&2, B.Encoding>, +suffix: List<&2, B.Encoding>,
    +sym: U32, +len: U32, +code: U32, accepted: Valid<xs, cursor, limit>,
    trail: {List.reverse.go(&2, B.Encoding, rev, Con{B.Encoding{sym, len, code}, suffix}) == C.ordered(xs, cursor) : List<&2, B.Encoding>}) ->
    Entry.Entry<xs, len, code, Member.count_before(C.ordered(xs, cursor), List.length(&2, B.Encoding, rev), len)>:
  +i = List.length(&2, B.Encoding, rev)
  +e : B.Encoding = B.Encoding{sym, len, code}
  +part = List.reverse.go(&2, B.Encoding, rev, Con{e, suffix})
  at : Member.At(~B.Encoding, C.ordered(xs, cursor), i, e) = (%trail : Member.At(~B.Encoding, _, i, e); Member.head_after(~B.Encoding, rev, e, suffix))
  certificate(xs, cursor, limit, i, sym, len, code, accepted, at)

def gap_fit(+root: U32, +len: U32, le: N.le(U32.to_nat(len), U32.to_nat(root)), wide: N.lt(U32.to_nat(root), 32n)) -> N.lt(U32.to_nat(U32.sub(root, len)), 32n):
  +r = U32.to_nat(root)
  +l = U32.to_nat(len)
  %Equal.sym(Nat, U32.to_nat(U32.sub(root, len)), Nat.sub(r, l), L.u32_sub_nat(root, len, le)) : N.lt(_, 32n)
  N.lt_of_le_of_lt(Nat.sub(r, l), r, 32n, N.sub_le(r, l), wide)

def miss_from_bound(+xs: List<&2, B.Code>, +msb: Bool, +root: U32, +short: U32, +long: U32, +s: U32, +a: U32, +b: U32, +ra: Nat, +rb: Nat,
    +limit: Nat, modulus: {L.pow2(32n) == limit : Nat}, short_fits: N.le(U32.to_nat(short), U32.to_nat(root)), longer: N.lt(U32.to_nat(root), U32.to_nat(long)),
    root_fits: N.lt(U32.to_nat(root), 32n), len_fit: N.lt(U32.to_nat(short), 32n), gap: N.lt(U32.to_nat(U32.sub(root, short)), 32n),
    valid_a: N.lt(U32.to_nat(a), L.pow2(U32.to_nat(short))), bound: N.lt(ra, Count.nat_tally(xs, U32.to_nat(short))),
    ka: {U32.to_nat(a) == Nat.add(Bands.start(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(short), xs), ra) : Nat},
    long_code: Entry.Entry<xs, long, b, rb>, enough: Bounds.Bounds(U32.to_nat(root), Assign.repetitions(root, short), Assign.short_position(msb, root, short, a), Assign.step_size(msb, short), limit)) ->
    Frame.Miss(True{}, Frame.patch(False{}, msb, root, 0, B.Encoding{s, short, a}, A.Leaf{0}), U32.to_nat(root), B.prefix(msb, root, long, b)):
  Entry.Canonical{nl, bl, width, fit, kb, valid_b} = long_code
  (safe, room) = enough
  +n = Assign.repetitions(root, short)
  +i = Assign.short_position(msb, root, short, a)
  +step = Assign.step_size(msb, short)
  +q = B.prefix(msb, root, long, b)
  +ld = U32.to_nat(long)
  +w = N.le_of_lt(ld, 32n, N.lt_trans(ld, 17n, 32n, width, {==}))
  (safe, Root.no_visit(Fill.visited(n, i, step, q), n, i, step, q, limit, modulus, room, {==},
    hit => Root.excludes(~List<&2, B.Code>, ~Count.nat_tally, xs, msb, root, short, long, a, b, ra, rb, short_fits, longer, w, root_fits, len_fit,
      gap, valid_a, valid_b, bound, ka, kb, hit)))

def miss_one(is_long: Bool, +xs: List<&2, B.Code>, +msb: Bool, +root: U32, +short: U32, +long: U32, +s: U32, +a: U32, +b: U32, +ra: Nat, +rb: Nat,
    +limit: Nat, +word: {L.pow2(32n) == limit : Nat}, e: {U32.is_gt(short, root) == is_long : Bool}, longer: N.lt(U32.to_nat(root), U32.to_nat(long)),
    +root_fits: N.lt(U32.to_nat(root), 32n), twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    short_code: Entry.Entry<xs, short, a, ra>, long_code: Entry.Entry<xs, long, b, rb>, table: A.Tree) ->
    Frame.Miss(Frame.written(False{}, is_long), Frame.patch(is_long, msb, root, B.lens.max(xs, 0), B.Encoding{s, short, a}, table),
      U32.to_nat(root), B.prefix(msb, root, long, b)):
  match is_long short_code:
    case True{} _: Unit{}
    case False{} Entry.Canonical{nz, within, width, fit, ka, +valid_a}:
      +ss = U32.to_nat(short)
      +rr = U32.to_nat(root)
      +test : {Nat.is_lt(rr, ss) == False{} : Bool} = (%Depth.gt_lt(short, root) : {_ == False{} : Bool}; e)
      +short_fits = N.le_of_not_lt(rr, ss, test)
      +len_fit = N.lt_trans(ss, 17n, 32n, width, {==})
      +gap = gap_fit(root, short, short_fits, root_fits)
      miss_from_bound(xs, msb, root, short, long, s, a, b, ra, rb, limit, word, short_fits, longer, root_fits, len_fit, gap, valid_a, fit, ka,
        long_code, Bounds.short(msb, root, short, a, limit, word, short_fits, root_fits, len_fit, gap, valid_a, twice))
