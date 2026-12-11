import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-canonical-entry-proof.bend as Entry
import ./huff-cursors-proof.bend as C
import ./huff-plan-membership-proof.bend as M
import ./huff-plan-reserve-proof.bend as P
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-root-slot-proof.bend as Root
import ./huff-short-index-proof.bend as Short
import ./huff-wire-separation-proof.bend as Wire

def miss(long: Bool, +xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +i: Nat, +j: Nat, +s: U32, +l: U32, +c: U32,
    +len: U32, +code: U32, +sym: U32, +msb: Bool, +root: U32, +w: U32, +limit: Nat, +table: A.Tree,
    test: {U32.is_gt(l, root) == long : Bool}, earlier: N.lt(i, j), target: M.At(~B.Encoding, es, i, B.Encoding{sym, len, code}),
    +first: Entry.Entry<xs, len, code, M.count_before(es, i, len)>, +next: Entry.Entry<xs, l, c, M.count_before(es, j, l)>,
    max_fit: N.le(U32.to_nat(B.lens.max(xs, 0)), 32n), +wide: N.lt(U32.to_nat(root), 32n), twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    word: {L.pow2(32n) == limit : Nat}, read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}) ->
    Frame.Miss(Frame.written(False{}, long), Frame.patch(long, msb, root, B.lens.max(xs, 0), B.Encoding{s, l, c}, table), U32.to_nat(root), B.field(msb, root, w)):
  match long:
    case True{}: Unit{}
    case False{}:
      Entry.Canonical{nz, bound, width, rank, value, fits_code} = next
      +fits = P.length_short(root, l, test)
      Root.miss(msb, root, l, c, s, w, limit, word, fits, wide,
        N.lt_of_le_of_lt(U32.to_nat(l), U32.to_nat(root), 32n, fits, wide), Valid.gap_fit(root, l, fits, wide), fits_code, twice,
        field => Wire.separate(xs, es, i, j, sym, len, l, code, c, msb, w, max_fit, earlier, target, first, next, read, field))

def grow(+i: Nat, +j: Nat, earlier: N.lt(i, j)) -> N.lt(i, 1n+j):
  N.lt_trans(i, j, 1n+j, earlier, N.lt_succ_self(j))


def with_position(~T: Data, +es: List<&2, T>, +i: Nat, +e: T, result: Type,
    pos: M.At(~T, es, i, e) & M.At(~T, es, i, e),
    use: M.At(~T, es, i, e) -> M.At(~T, es, i, e) -> result) -> result:
  (now, later) = pos
  use(now)(later)
def path(tail: List<&2, B.Encoding>, +before: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +cursor: A.Tree,
    +i: Nat, +sym: U32, +len: U32, +code: U32, +msb: Bool, +root: U32, +w: U32, +limit: Nat, +ts: Assign.Tables,
    +earlier: N.lt(i, List.length(&2, B.Encoding, before)), target: M.At(~B.Encoding, C.ordered(xs, cursor), i, B.Encoding{sym, len, code}),
    +first: Entry.Entry<xs, len, code, M.count_before(C.ordered(xs, cursor), i, len)>,
    +max_fit: N.le(U32.to_nat(B.lens.max(xs, 0)), 32n), +wide: N.lt(U32.to_nat(root), 32n), +twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    +word: {L.pow2(32n) == limit : Nat}, +read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    +accept: Valid.Valid<xs, cursor, limit>, +eq: {List.reverse.go(&2, B.Encoding, before, tail) == C.ordered(xs, cursor) : List<&2, B.Encoding>}) ->
    Frame.Path(False{}, msb, root, B.lens.max(xs, 0), tail, ts, U32.to_nat(root), B.field(msb, root, w)):
  match tail:
    case Nil{}: Unit{}
    case Con{B.Encoding{+s, +l, +c}, +rest}:
      +j = List.length(&2, B.Encoding, before)
      +es = C.ordered(xs, cursor)
      +long = U32.is_gt(l, root)
      +entry : B.Encoding = B.Encoding{s, l, c}
      +max = B.lens.max(xs, 0)
      +next = Valid.in_plan(xs, cursor, limit, before, rest, s, l, c, accept, eq)
      with_position(~B.Encoding, es, i, B.Encoding{sym, len, code}, Frame.Path(False{}, msb, root, max, Con{entry, rest}, ts, U32.to_nat(root), B.field(msb, root, w)),
        M.copy(~B.Encoding, es, i, B.Encoding{sym, len, code}, target),
        now => later => (miss(long, xs, es, i, j, s, l, c, len, code, sym, msb, root, w, limit, Frame.table(False{}, ts), {==}, earlier, now, first, next,
            max_fit, wide, twice, word, read),
          path(rest, Con{entry, before}, xs, cursor, i, sym, len, code, msb, root, w, limit, Frame.save(long, msb, root, max, entry, ts),
            grow(i, j, earlier), later, first, max_fit, wide, twice, word, read, accept, eq)))
